"""Run the actual rank, slot and dyadic readout code at exact capacities.

Use python-flint 0.9.0. The shared public numerical constants and
exponentials are certified with Arb in check_cube and check_matchk.
"""
from collections import Counter
from check_diversity import interval, limit, slots, fits
import check_cube as model


def main():
    seen = Counter()
    suites = [
        # N, M, promised min and max. Both cases save an integer slot.
        (4,2,1,2), (5,10,1,5),
        # Larger alphabet than length, using knowledge of the band.
        (6,11,6,6), (7,12,6,7),
        # All-distinct and repeated values at the same one-slot budget.
        (5,4,4,4), (6,5,5,5),
        # Small support only. A full uniform slot schedule costs more.
        (24,24**3,2,4), (32,32**4,2,4),
    ]
    for n,m,a,z in suites:
        b = interval(n,m,a,z)
        failures = [d for d in range(a,z+1) if not fits(m,b-1,d)]
        assert failures and max(slots(m,d) for d in range(a,z+1))==b
        for d in range(a,z+1):
            x = [(m-1-v)%m for v in range(d)]
            x += [x[-1]]*(n-d)
            if d>=3 and m>2*d:
                x[-(n-d+1):] = [0]*(n-d+1)
                x[0],x[1] = m-1,1
            assert len(set(x))==d
            model.check(x,m,b,True)
            seen[d <= b*b] += 1
        print("N",n,"M",m,"D",a,z,"slots",b,"all-D slots",limit(n,m),
              "witnesses for failure of B-1",failures,flush=True)
    assert min(seen.values())>0 and len(seen)==2
    assert model.stats["dense"] == seen[False] and model.stats["small"] == seen[True]
    print("PASS",dict(sorted(model.stats.items())))


if __name__ == "__main__":
    main()
