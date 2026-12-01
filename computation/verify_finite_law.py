"""Compare the E05 law with independent tree enumeration and known formulas."""
from fractions import Fraction as F
from math import comb, factorial, prod

from finite_law import distribution, support

from collections import Counter
from itertools import combinations
from fractions import Fraction
from known_moments import moments


def insertions(tree, new):
    yield tree, new
    if isinstance(tree, tuple):
        left, right = tree
        for new_left in insertions(left, new):
            yield new_left, right
        for new_right in insertions(right, new):
            yield left, new_right


def depth(tree, weights, level=0):
    if isinstance(tree, int):
        return weights[tree] * level
    return sum(depth(child, weights, level + 1) for child in tree)


def exhaustive(weights, model):
    n = len(weights)
    out = Counter()
    if model == "pda":
        trees = [0]
        for label in range(1, n):
            trees = [new for old in trees for new in insertions(old, label)]
        for tree in trees:
            out[depth(tree, weights)] += 1
        normalizer = prod(range(1, 2*n-2, 2))
    else:
        def coalesce(lineages, cost):
            if len(lineages) == 1:
                out[cost] += 1
                return
            for i, j in combinations(range(len(lineages)), 2):
                merged = lineages[i] + lineages[j]
                rest = [w for k, w in enumerate(lineages) if k != i and k != j]
                coalesce(rest + [merged], cost + merged)

        coalesce(list(weights), 0)
        normalizer = prod(comb(k, 2) for k in range(2, n+1))
    assert sum(out.values()) == normalizer
    return {d: Fraction(c, normalizer) for d, c in out.items()}, normalizer





def main():
    totals = {"pda": 0, "yule": 0}
    for model in totals:
        for n in range(2, 33):
            law = distribution(n, model)
            first, last = support(n)
            assert len(law.counts) == last - first + 1 and min(law.counts) > 0
            k = n.bit_length() - 1
            if model == "pda":
                assert law.total == comb(2*n - 2, n - 1) // n
                assert law.counts[0] == comb(2**k, n - 2**k)
            else:
                assert law.total == factorial(n - 1)
                if n == 2**k:
                    denominator = prod((2**j - 1)**(2**(k-j)) for j in range(1,k+1))
                    assert F(law.counts[0], law.total) == F(1, denominator)
            assert law.counts[-1] == 2**(n - 2)
            known = moments([1]*n, model)
            m1 = n * law.moment_over_log(-1)
            m2 = n**2 * law.moment_over_log(-2)
            assert m1 == known["mean_D"] and m2 - m1**2 == known["var_D"]
            assert law.quantile_s(1) == first
            assert law.quantile_s(F(1,law.total)) == last
            if n <= 7:
                pmf, count = exhaustive([1]*n, model)
                totals[model] += count
                result = {r["S"]: r["probability"] for r in law.rows()}
                assert pmf == result
                assert law.moment_over_log(2) == sum(F(n,s)**2 * p for s,p in pmf.items())
                previous = F(0)
                for row in law.rows():
                    s, p = row["S"], row["cdf"]
                    assert row["J_over_log2_n"] == F(n, s)
                    assert row["count"] == row["probability"] * law.total
                    assert previous + row["probability"] == p == law.cdf_at_s(s)
                    assert law.quantile_s(p) == law.quantile_s((previous+p)/2) == s
                    previous = p
                for x in (F(0), F(1), F(1,2), F(2,3), F(8,9), F(99,100)):
                    # Independent exact raw-J comparison, using only powers of integers.
                    actual = sum(p for s,p in pmf.items()
                                 if n**(n*x.denominator) <= 2**(x.numerator*s))
                    assert law.cdf(x) == actual
    assert distribution(4, "pda").counts == (1,4)
    assert distribution(4, "yule").counts == (2,4)
    assert distribution(6, "pda").counts == (6,8,8,4,16)
    assert distribution(6, "yule").counts == (40,32,24,8,16)
    for model in totals:
        print(f"{model}: full atom probabilities checked against {totals[model]} "
              "labelled trees or pair-merge histories across n=2..7.")
    print("Support, extremes and first two Sackin moments checked through n=32 "
          "under both models. Exact raw-J tails and atom-boundary quantiles passed.")


if __name__ == "__main__":
    main()
