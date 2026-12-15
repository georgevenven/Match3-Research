# Replaying the spread bound

The quantitative result [in the note](README.md#4-proof-of-the-verified-inequality) uses Lean 4.35.0. The main Match3 project uses a different toolchain. These five files import the [original Hermes proof](https://github.com/NousResearch/math-and-science/tree/4b8b4f146622a6a6f1438a64589c05ccb72d5380/post_seth_attention_spread_barrier/lean), including its definition of `SpreadBoundedGapEmbedding`. No edit to that project is needed.

## From a clean checkout

With Git, Python 3.11 or later and Elan installed, run the following in `beyond/Li`. The upstream fetch and mathlib cache download need network access. The proof driver itself works offline.

```sh
here="$PWD"
tmp="$(mktemp -d)"
git clone --filter=blob:none --no-checkout https://github.com/NousResearch/math-and-science.git "$tmp/solutions"
git -C "$tmp/solutions" sparse-checkout set post_seth_attention_spread_barrier/lean
git -C "$tmp/solutions" checkout --detach 4b8b4f146622a6a6f1438a64589c05ccb72d5380
cd "$tmp/solutions/post_seth_attention_spread_barrier/lean"
lake exe cache get
python3 -B "$here/replay.py" "$PWD" --list
lake env python3 -B "$here/replay.py" "$PWD"
```

The helper compares all 24 imported upstream sources against [their SHA-256 digests](upstream.sha256), checks the mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` in the upstream manifest, and checks the Lean version. Use the dependencies installed from that manifest. The checks do not attest arbitrary locally installed mathlib binaries.

The driver compiles all 29 modules in dependency order with a fresh temporary output directory. It checks the five explicit axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The earlier upstream proof is also compiled through `Main`. Upstream linter advisories are allowed. A failed compilation, an unexpected axiom, a missing report or a local warning fails the run. See the [recorded replay](../../verification/spread-product.txt).

## What each file establishes

| File | Role |
| --- | --- |
| [TensorWitness.lean](TensorWitness.lean) | Tensor a cube witness on disjoint coordinate blocks. Keep unused bits at zero. Prove unit absolute mass, origin mass at least $4^{-q}$ and cancellation below degree $qj$. |
| [Amplified.lean](Amplified.lean) | Use a stronger amplifier parameter $p+2q$ with exactly $2^p$ summands. Establish value bounds and a monomial rank bound. |
| [Pairing.lean](Pairing.lean) | Use the upstream block lift, the sign at the origin and the rank inequality to bound $3^{qj}$. |
| [Prices.lean](Prices.lean) | Handle floors and the short-input case. Apply the upstream numerical inequality at $q^2\lfloor m/q\rfloor$. |
| [SpreadProduct.lean](SpreadProduct.lean) | Assemble `barrier`, `coarse`, `polynomialCutoff` and `noEmbedding` under the original hypotheses. |

The last theorem is a finite exclusion. If $L\ge2$, $L^2\le2m$, $1\le d\le L^s$, $p+1\le A L$, $W/\Delta\le C$ and an embedding exists, then
$$
 L\ \le\ \left(921600\,C A\,[4(s+2)]^2\right)^2 .
$$
Taking fixed $s,A,C$ excludes a family at unbounded lengths. The interpretation of the paper's asymptotic parameters, the short proof by ordinary powers, and the exact finite stress case are explained separately in the note.

For a small independent check requiring only the Python standard library, run `python3 -B check.py` from this directory and compare with [check.txt](check.txt). This evaluates concrete identities and inequalities and has no role as a premise in Lean.

## Typesetting the paper

Run the following in [the paper directory](paper). The source is self-contained and uses the standard pdfLaTeX packages named in its preamble. The hyperlinks point to the sources and literature.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~
