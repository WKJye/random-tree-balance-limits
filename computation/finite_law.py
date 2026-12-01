"""Exact law of J=n*log2(n)/S for equal-weight full binary trees (n >= 2).

python3 finite_law.py 6 --model pda --full --cdf 0.85 --quantile 1/2
Rows encode the exact balance point by the rational J/log2(n).
"""
from argparse import ArgumentParser
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate
import json
from math import ceil, comb, factorial

from decimal import Context, Decimal, ROUND_HALF_EVEN


def log_interval(value, precision):
    """The two neighbours of a correctly rounded decimal natural logarithm."""
    context = Context(prec=precision, rounding=ROUND_HALF_EVEN)
    rounded = Decimal(value).ln(context=context)
    return Fraction(context.next_minus(rounded)), Fraction(context.next_plus(rounded))


def support(n):
    """Minimum and maximum external path length for n leaves, including n=1."""
    if type(n) is not int or n < 1:
        raise ValueError("leaf count must be a positive integer")
    k = n.bit_length() - 1
    return n * (k + 2) - (1 << (k + 1)), (n - 1) * (n + 2) // 2


def _rational(value):
    if isinstance(value, (bool, float)):
        raise ValueError("use a fraction or decimal string for an exact query")
    return Fraction(value)


@dataclass(frozen=True)
class BalanceLaw:
    n: int
    model: str
    first: int
    counts: tuple
    cumulative: tuple

    @property
    def last(self):
        return self.first + len(self.counts) - 1

    @property
    def total(self):
        return self.cumulative[-1]

    def rows(self):
        """Yield atoms in increasing J, each with inclusive CDF."""
        for i in reversed(range(len(self.counts))):
            s = self.first + i
            hits = self.counts[i]
            yield {"S": s, "J_over_log2_n": Fraction(self.n, s),
                   "count": hits, "probability": Fraction(hits, self.total),
                   "cdf": Fraction(self.total - self.cumulative[i] + hits, self.total)}

    def cdf_at_s(self, s):
        """P(J <= n*log2(n)/s) for a positive integer s."""
        if type(s) is not int or s <= 0:
            raise ValueError("S threshold must be a positive integer")
        if s <= self.first:
            return Fraction(1)
        if s > self.last:
            return Fraction(0)
        return 1 - Fraction(self.cumulative[s - self.first - 1], self.total)

    def cdf(self, balance):
        """P(J <= balance) at an exact rational balance threshold."""
        x = _rational(balance)
        if x <= 0:
            return Fraction(0)
        if x >= 1:
            return Fraction(1)
        if self.n & (self.n - 1) == 0:
            cutoff = ceil(self.n * (self.n.bit_length() - 1) / x)
        else:
            # log2(n) is irrational here, so refinement must separate the
            # quotient from the neighbouring integer. Decimal.ln is correctly
            # rounded; the imported helper returns enclosing rational endpoints.
            digits = 24
            while True:
                nlo, nhi = log_interval(self.n, digits)
                two_lo, two_hi = log_interval(2, digits)
                cutoff = ceil(self.n * nlo / (x * two_hi))
                if cutoff == ceil(self.n * nhi / (x * two_lo)):
                    break
                digits *= 2
        return self.cdf_at_s(cutoff)

    def quantile_s(self, probability):
        """Return S whose atom is the left quantile of J, for 0 < p <= 1."""
        p = _rational(probability)
        if not 0 < p <= 1:
            raise ValueError("quantile probability must lie in (0, 1]")
        rank_from_small_s = (1 - p) * self.total
        return self.first + bisect_right(self.cumulative, rank_from_small_s)

    def moment_over_log(self, exponent):
        """Exact E[(J/log2(n))**r] for an integer r."""
        if type(exponent) is not int:
            raise ValueError("use an integer exponent for a rational moment")
        value = sum(c * Fraction(self.n, s) ** exponent
                    for s, c in enumerate(self.counts, self.first))
        return value / self.total


def distribution(n, model):
    """Count plane trees (PDA) or BST permutations (Yule) by Sackin index."""
    first, last = support(n)
    if n < 2:
        raise ValueError("J requires at least two leaves")
    if model not in ("pda", "yule"):
        raise ValueError("model must be pda or yule")
    total = comb(2*n - 2, n - 1) // n if model == "pda" else factorial(n - 1)
    # The radix is a power of 256 strictly greater than any coefficient
    # at any size through n. Nonnegative convolutions never carry.
    cell_bytes = (total.bit_length() + 7) // 8
    cell_bits = 8 * cell_bytes
    starts = [0] + [support(m)[0] for m in range(1, n + 1)]
    polynomials = [0, 1]
    for m in range(2, n + 1):
        packed = 0
        for i in range(1, m // 2 + 1):
            j = m - i
            multiplicity = 1 if i == j else 2
            if model == "yule":
                multiplicity *= comb(m - 2, i - 1)
            shift = m + starts[i] + starts[j] - starts[m]
            block = multiplicity * (polynomials[i] * polynomials[j])
            packed += block << (cell_bits * shift)
        polynomials.append(packed)
    data = polynomials[-1].to_bytes((last - first + 1) * cell_bytes, "little")
    counts = tuple(int.from_bytes(data[i:i + cell_bytes], "little")
                   for i in range(0, len(data), cell_bytes))
    return BalanceLaw(n, model, first, counts, tuple(accumulate(counts)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--model", choices=("pda", "yule"), required=True)
    parser.add_argument("--full", action="store_true", help="print every mass and CDF")
    parser.add_argument("--cdf", action="append", default=[], metavar="x")
    parser.add_argument("--quantile", action="append", default=[], metavar="p")
    args = parser.parse_args()
    try:
        law = distribution(args.n, args.model)
        result = {"n": law.n, "model": law.model, "S_min": law.first, "S_max": law.last,
                  "atoms": len(law.counts), "total_count": law.total,
                  "J_atom": "n*log2(n)/S",
                  "cdf": {x: law.cdf(x) for x in args.cdf}, "quantiles": {}}
        for p in args.quantile:
            s = law.quantile_s(p)
            result["quantiles"][p] = {"S": s, "J_over_log2_n": Fraction(law.n, s)}
        if args.full:
            result["pmf"] = list(law.rows())
        print(json.dumps(result, default=str, indent=2))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
