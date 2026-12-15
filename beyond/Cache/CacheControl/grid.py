"""Finite grid arithmetic utilities for CacheControl.

Implements length-invariant finite dyadic grids Q = 2^B and exact modular
arithmetic for four arithmetic regimes:
  - ``dyadic_large``: M = Q = 2^B (full dyadic grid; exact bit-mask wraparound).
  - ``prime_large``:  M = p_B < 2^B (largest prime < Q with gcd(p_B, 6) = 1;
                      eliminates mod-2 and mod-3 additive subgroups).
  - ``dyadic_small``: M = 2 * n_ref (power-of-two small modulus dividing Q).
  - ``dyadic_lift``:  M = Q with inputs restricted to multiples of Q // (2 * n_ref),
                      providing an exact modular isomorphism with ``dyadic_small``
                      on the identical B-bit grid encoding.

Also provides IEEE-754 float32 scalar quantization via ``struct`` so the exact
softmax simulator can verify numerical margins under both float64 and float32.
"""

from __future__ import annotations

import math
import struct
from dataclasses import dataclass
from typing import Tuple

# Pre-verified largest primes < 2^B with gcd(p, 6) = 1 for common grid bit widths.
_PRIME_BY_BITS: dict[int, int] = {
    8: 251,
    10: 1021,
    12: 4093,
    14: 16381,
    16: 65521,
    18: 262139,
    20: 1048573,
    22: 4194301,
    24: 16777213,
    26: 67108859,
    28: 268435399,
}


def is_prime(n: int) -> bool:
    """Deterministic trial-division primality test (fast for n < 2^32)."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def largest_prime_below_power_of_two(grid_bits: int) -> int:
    """Return the largest prime p < 2**grid_bits with gcd(p, 6) == 1."""
    if grid_bits < 4:
        raise ValueError(f"grid_bits must be >= 4, got {grid_bits}")
    if grid_bits in _PRIME_BY_BITS:
        return _PRIME_BY_BITS[grid_bits]
    cand = (1 << grid_bits) - 1
    if cand % 2 == 0:
        cand -= 1
    while cand >= 5:
        if cand % 3 != 0 and is_prime(cand):
            return cand
        cand -= 2
    raise ValueError(f"No prime coprime to 6 found below 2**{grid_bits}")


@dataclass(frozen=True)
class GridSpec:
    """Specification of finite-grid modular arithmetic shared across all lengths.

    Attributes:
        regime: One of ``dyadic_large``, ``prime_large``, ``dyadic_small``,
            ``dyadic_lift``.
        grid_bits: Bit width B of the finite grid Q = 2^B.
        grid_size: Q = 2^B.
        modulus: Active arithmetic modulus M (1 <= M <= Q).
        base_modulus: For ``dyadic_lift``, the underlying small modulus M_small
            lifted into Q; otherwise equals ``modulus``.
        lift_scale: Integer lift factor Q // M when M divides Q and lifting is
            active; 1 otherwise.
        residue_match_mod: Small subgroup modulus g = gcd(modulus, 12) used by
            residue-matched negative sampling countermeasures (1 for prime M).
    """

    regime: str
    grid_bits: int
    grid_size: int
    modulus: int
    base_modulus: int
    lift_scale: int
    residue_match_mod: int

    def to_grid_int(self, x: int) -> int:
        """Map x in Z_M losslessly into the B-bit finite grid {0, ..., Q - 1}.

        For ``dyadic_small`` (M | Q), scales by Q // M so that a small instance
        and its ``dyadic_lift`` counterpart produce byte-identical grid integers.
        For ``prime_large`` and ``dyadic_large``, uses x % M directly.
        """
        xm = x % self.modulus
        if self.regime == "dyadic_small":
            return xm * (self.grid_size // self.modulus)
        return xm

    def from_grid_int(self, u: int) -> int:
        """Inverse of ``to_grid_int`` on valid grid images."""
        if self.regime == "dyadic_small":
            step = self.grid_size // self.modulus
            return (u // step) % self.modulus
        return u % self.modulus


def make_grid_spec(
    regime: str = "dyadic_large",
    grid_bits: int = 20,
    small_modulus: int = 64,
) -> GridSpec:
    """Construct a validated ``GridSpec`` for a given arithmetic regime.

    Args:
        regime: Arithmetic regime name.
        grid_bits: Bit width B of the length-invariant finite grid Q = 2^B.
        small_modulus: Power-of-two small modulus for ``dyadic_small`` / ``dyadic_lift``.
    """
    if grid_bits < 6 or grid_bits > 30:
        raise ValueError(f"grid_bits must be in [6, 30], got {grid_bits}")
    q = 1 << grid_bits

    if regime == "dyadic_large":
        m = q
        return GridSpec(
            regime=regime,
            grid_bits=grid_bits,
            grid_size=q,
            modulus=m,
            base_modulus=m,
            lift_scale=1,
            residue_match_mod=math.gcd(m, 12),
        )

    if regime == "prime_large":
        m = largest_prime_below_power_of_two(grid_bits)
        return GridSpec(
            regime=regime,
            grid_bits=grid_bits,
            grid_size=q,
            modulus=m,
            base_modulus=m,
            lift_scale=1,
            residue_match_mod=math.gcd(m, 12),  # 1
        )

    if regime in ("dyadic_small", "dyadic_lift"):
        if small_modulus < 4 or (small_modulus & (small_modulus - 1)) != 0:
            raise ValueError(
                f"small_modulus must be a power of 2 >= 4, got {small_modulus}"
            )
        if small_modulus > q:
            raise ValueError(
                f"small_modulus ({small_modulus}) exceeds grid_size ({q})"
            )
        scale = q // small_modulus
        if regime == "dyadic_small":
            return GridSpec(
                regime=regime,
                grid_bits=grid_bits,
                grid_size=q,
                modulus=small_modulus,
                base_modulus=small_modulus,
                lift_scale=scale,
                residue_match_mod=math.gcd(small_modulus, 12),
            )
        return GridSpec(
            regime=regime,
            grid_bits=grid_bits,
            grid_size=q,
            modulus=q,
            base_modulus=small_modulus,
            lift_scale=scale,
            residue_match_mod=math.gcd(q, 12),
        )

    raise ValueError(
        f"Unknown arithmetic regime {regime!r}; expected one of "
        "('dyadic_large', 'prime_large', 'dyadic_small', 'dyadic_lift')"
    )


def lift_to_grid(x: int, spec: GridSpec) -> int:
    """Convenience wrapper mapping x in Z_M to its B-bit finite-grid integer."""
    return spec.to_grid_int(x)


def mod_add(a: int, b: int, modulus: int) -> int:
    """Exact modular addition (a + b) mod M."""
    return (a + b) % modulus


def mod_sub(a: int, b: int, modulus: int) -> int:
    """Exact modular subtraction (a - b) mod M."""
    return (a - b) % modulus


def mod_neg(a: int, modulus: int) -> int:
    """Exact modular negation (-a) mod M."""
    return (-a) % modulus


def mod_complement_2(x: int, target: int, modulus: int) -> int:
    """Exact required partner y such that (x + y + target) == 0 (mod M)."""
    return (-x - target) % modulus


def mod_complement_3(x: int, y: int, target: int, modulus: int) -> int:
    """Exact required partner z such that (x + y + z) == target (mod M)."""
    return (target - x - y) % modulus


def bipolar_bits(u: int, num_bits: int) -> Tuple[float, ...]:
    """Encode non-negative integer u < 2**num_bits as bipolar {-1.0, +1.0}^num_bits.

    MSB-first ordering. For any u, v in [0, 2**num_bits), the inner product is
        <bipolar_bits(u), bipolar_bits(v)> = num_bits - 2 * HammingDistance(u, v),
    which equals +num_bits iff u == v and is <= num_bits - 2 otherwise.
    """
    if u < 0 or u >= (1 << num_bits):
        raise ValueError(f"u={u} out of range for num_bits={num_bits}")
    return tuple(
        1.0 if ((u >> shift) & 1) else -1.0
        for shift in range(num_bits - 1, -1, -1)
    )


def harmonic_features(
    u: int, grid_size: int, harmonics: Tuple[int, ...] = (1, 2, 4, 8, 16)
) -> Tuple[float, ...]:
    """Exact-remainder Fourier features (cos, sin) on the finite grid Z_{grid_size}.

    Computes integer remainders (u * k) % grid_size before float conversion so
    phase wraps are exact even for large grids.
    """
    two_pi_over_q = 2.0 * math.pi / float(grid_size)
    out: list[float] = []
    for k in harmonics:
        rem = (u * k) % grid_size
        ang = float(rem) * two_pi_over_q
        out.append(math.cos(ang))
        out.append(math.sin(ang))
    return tuple(out)


def f32(val: float) -> float:
    """Round a Python float to exact IEEE-754 binary32 precision."""
    return struct.unpack("<f", struct.pack("<f", val))[0]
