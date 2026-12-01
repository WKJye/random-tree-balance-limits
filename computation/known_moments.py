"""Conditional variance and the model-specific depth-moment identities."""
from math import comb
from fractions import Fraction


def moments(weights, model="yule"):
    """Exact E[D] and Var[D] from known unweighted Sackin/depth-variance formulas."""
    weights = tuple(map(Fraction, weights))
    n = len(weights)
    mean_w = sum(weights) / n
    weight_ss = sum((w - mean_w) ** 2 for w in weights)
    if model == "yule":
        h = sum(Fraction(1, k) for k in range(1, n + 1))
        h2 = sum(Fraction(1, k * k) for k in range(1, n + 1))
        mean_s = 2 * n * (h - 1)
        var_s = 7 * n * n - n - 2 * n * h - 4 * n * n * h2
        mean_v = Fraction(2 * (n + 1), n) * h + Fraction(1, n) - 5
    else:
        # (2n-2)!! / (2n-3)!!
        ratio = Fraction(4 ** (n - 1), comb(2 * n - 2, n - 1))
        mean_s = n * (ratio - 1)
        var_s = (Fraction(n * (10 * n * n - 3 * n - 1), 3)
                 - comb(n + 1, 2) * ratio - n * n * ratio ** 2)
        mean_v = (Fraction((2 * n - 1) * (n - 1), 3 * n)
                  - Fraction(n - 1, 2 * n) * ratio)
    topology = mean_w ** 2 * var_s
    assignment = weight_ss * mean_v * n / (n - 1)
    return {"mean_D": mean_w * mean_s, "var_D": topology + assignment,
            "variance_between_shapes": topology, "variance_within_shapes": assignment}
