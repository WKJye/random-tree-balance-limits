"""Compare four analytic raw moments with exact Catalan tree enumeration."""
from collections import Counter
from fractions import Fraction
from math import comb
from certify_gap import make_moments


def sackin_distributions(last):
    counts = [Counter(), Counter({0: 1})]
    for n in range(2, last+1):
        row = Counter()
        for left in range(1, n):
            for a, ca in counts[left].items():
                for b, cb in counts[n-left].items():
                    row[n+a+b] += ca*cb
        counts.append(row)
    return counts


def binom_rational(x, n):
    value = Fraction(1)
    for i in range(n):
        value *= (x-i)/(i+1)
    return value


def check():
    polys = make_moments()
    last = 30
    for n, row in enumerate(sackin_distributions(last)):
        if n == 0:
            continue
        assert sum(row.values()) == comb(2*n-2, n-1)//n
        for power, poly in enumerate(polys, start=1):
            predicted = sum(Fraction(num,den) * (-4)**n * binom_rational(Fraction(k,2),n)
                            for k,num,den in poly)
            observed = sum(multiplicity * length**power for length,multiplicity in row.items())
            assert predicted == observed, (n,power,predicted,observed)
    print(f"Exact Catalan count and moments 1 through 4 agreed for n = 1 through {last}.")


if __name__ == '__main__':
    check()
