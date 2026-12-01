"""Verify the exact number of marked Catalan trees with a given union length.

Each ordered binary shape with n leaves and each unordered choice of k leaves is
equally likely. Enumerate their root-to-leaf edge sets independently of the
closed count in equation (2) of the heterogeneous-weight note. Only the Python
standard library is needed.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def catalan(m):
    return comb(2 * m, m) // (m + 1)


def formula_counts(n, k):
    """Count trees and k-subsets, indexed by the size of their edge union."""
    if not 1 <= k <= n:
        raise ValueError("Require 1 <= k <= n.")
    u = n - k
    if u == 0:
        return {2 * k - 2: catalan(n - 1)}
    counts = {}
    for j in range(1, u + 1):
        forest, rem = divmod(j * comb(2 * u - j, u), 2 * u - j)
        assert rem == 0
        placements = comb(j + 2 * k - 2, 2 * k - 2)
        counts[j + 2 * k - 2] = catalan(k - 1) * placements * (2**j) * forest
    return counts


@cache
def ordered_trees(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for i in range(1, n)
                 for left in ordered_trees(i) for right in ordered_trees(n - i))


def leaf_edge_sets(tree, path=()):
    if tree is None:
        # A nonempty binary address identifies an edge by its child endpoint.
        yield frozenset(path[:i] for i in range(1, len(path) + 1))
        return
    for side, child in enumerate(tree):
        yield from leaf_edge_sets(child, path + (side,))


def marked_depth_moments(n):
    """Closed E[1/D] and E[1/D^2] for one uniformly marked leaf (n >= 2)."""
    m = n - 1
    ratio = Fraction(4**m, comb(2 * m, m))
    odd_harmonics = sum((Fraction(2, 2 * j - 1) for j in range(1, m + 1)), Fraction())
    return ratio / (2 * m), (odd_harmonics + ratio / m) / (4 * m)


def main():
    pairs = selections = 0
    for n in range(2, 9):
        observed = [Counter() for _ in range(n + 1)]
        for tree in ordered_trees(n):
            edges = tuple(leaf_edge_sets(tree))
            for k in range(1, n + 1):
                for subset in combinations(edges, k):
                    observed[k][len(frozenset.union(*subset))] += 1
        for k in range(1, n + 1):
            predicted = formula_counts(n, k)
            assert observed[k] == predicted, (n, k, observed[k], predicted)
            total = sum(predicted.values())
            assert total == catalan(n - 1) * comb(n, k)
            pairs += 1
            selections += total
    # The closed moments follow from -log(1-2T) and Li_2(2T), T=z+T^2.
    for n in range(2, 129):
        counts = formula_counts(n, 1)
        total = sum(counts.values())
        assert total == comb(2 * n - 2, n - 1)
        for r, moment in enumerate(marked_depth_moments(n), start=1):
            measured = sum((Fraction(count, depth**r) for depth, count in counts.items()), Fraction())
            assert measured / total == moment, (n, r)
    print(f"Verified all atoms for {pairs} (n,k) pairs, n=2..8, including k=n; "
          f"{selections:,} marked trees enumerated.")
    print("Verified both closed inverse moments of a single marked leaf for n=2..128.")


if __name__ == "__main__":
    main()
