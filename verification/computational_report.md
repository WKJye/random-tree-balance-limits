# Executed computational checks

All checks below use the public package's programs on 2 December 2026. The full probability computations use integers or rational arithmetic. The separate Airy quantiles and plotted display coordinates are floating-point calculations.

| Program | Coverage and observed outcome |
| --- | --- |
| `verify_marked.py` | 35 pairs of leaf and mark counts for 2–8 leaves, including all-marked endpoints. All atoms agreed over 129,331 marked trees. Both inverse-depth formulas for one mark agreed for every leaf count from 2 through 128. |
| `verify_finite_law.py` | Every atom under both models matched independent enumeration at 2–7 leaves, over 11,464 PDA labelled trees and 59,602 Yule pair-merge histories. Support, endpoint counts and the first two Sackin moments passed through 32 leaves. Raw-score CDFs and atom-boundary quantiles also passed. |
| `check_pmf.py` | For 100 leaves every one of the 4,378 integer coefficients in each model and both total counts matched the archived table. The path lengths giving left score medians are 1,626 for PDA and 828 for Yule. |
| `check_moments.py` | The exact tree count and all four path-length moments agreed between the bivariate recurrence and coefficient formulas for leaf counts 1–30. |
| `sharp_small.py` | Exact finite ranking for 2–199 leaves. Largest at 54, in (0.01713540527727142137609890, 0.01713540527727142137610202). Second at 53, in (0.01713532562038532742730879, 0.01713532562038532742731184). Largest remaining upper endpoint 0.01713423869733070022685628. |
| `certify_gap.py` | Fourth-moment interval computation at each integer from 2 to 131,071. The greatest upper endpoint over 200–131,071 is below 0.017082 and occurs at 200. The maximum of this bound over the entire computational range occurs at 64 and is below 0.018171. The analytic argument in Theorem 3.2 treats every larger size. |
| `airy_quantiles.R` | The five reciprocal-area quantiles computed using 15 and 35 Airy zeros agree to six decimal places. In order of cumulative probability 0.025, 0.25, 0.50, 0.75 and 0.975 the results are 0.361106, 0.491109, 0.582425, 0.689056 and 0.925344. The series truncation comparison is a numerical check. |
| `draw_cdf.py` | Regenerated the vector PDF directly from the two exact 100-leaf histograms. |

The programs use distinct evidence for three purposes. Small labelled-tree and marked-tree enumerations check the recurrences against the sampling models. The interval computations establish strict inequalities on their finite ranges. Distributional convergence and the analytic tail for unbounded leaf counts use mathematical proofs.

Tectonic built the 10-page manuscript including its bibliography. The final log had no unresolved references or overfull boxes. Every page was rendered and the position of the figure, labels, formulas and bibliography was checked visually.
