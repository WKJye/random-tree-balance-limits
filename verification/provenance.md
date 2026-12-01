# Provenance and scope

The mathematical sources are the committed files of `WKJye/broom-tree-proofs` at `d351da7e89af23a164b573d0624170869d1a4b00`. The author name supplied for this edition is KJye Wang. This package uses a clean export of that commit. The public package is designed to stand alone without access to the original research workspace.

| Committed source | Use in this edition |
| --- | --- |
| `证明/03_逆矩与Airy极限.md` and `证明/04_随机树最大近似误差.md` | PDA reciprocal moments, corrected coefficient, global Jensen gap and finite ranking |
| `E05/异质叶权的极限与逆矩.md` | Weighted contour limit, finite marked-subtree distribution, sharp threshold and Yule dispersion |
| `E05/均匀树的倒数Airy极限.md`, `E05/Yule树的二阶分布.md`, `E05/有限树的精确分布.md` | Equal-weight law, CDFs, tails, quantiles, moment expansions and finite atom counts |
| `计算证书/随机树/{check_moments,sharp_small,certify_gap}.py` | Preserved scripts for the bivariate path-length moments, small-order ranking and fourth-moment intervals |
| `E05/{finite_law,verify_finite_law,verify_marked}.py`, `E05/100叶双模型精确概率表.json` | Finite law, independent checks, marked enumeration and integer-count table |
| Marked enumeration and depth-moment functions originally shared with E01/E04 | Only the helpers needed by the E05 verification programs are included. Their imports are local in this edition. |
| `Lean/` modules listed in `formalization/sources.tsv` | Transitive closure of the checked statements. Shared source modules can contain auxiliary results from adjoining topics. |
| `研究整合/书面证明与Lean对照.md`, `研究整合/核验.md`, `01-11证明原创性核查.md` | Historical cross-check against the formal source, supplemented by the public literature check for this version |

The new manuscript puts exchangeable abundance placement and the sharp inverse-moment threshold first. It unifies the equal-weight arguments and gives separate credit to the public proof of the equal-weight peak and coefficient. The exact 100-leaf figure is redrawn from raw counts. The R code reproduces the committed Airy-series calculation and compares two truncations. The companion critical-tilt study E05-1 pertains to the separate abundance-selection problem in P04. Here the abundance vector is prescribed before random placement. Models with mixed node outdegrees and clone-tree dynamics are outside the sampling laws studied here.

AI assistants contributed to proof exploration, derivations, Lean code, computations and drafting in the source project. AI tools assisted with the source cross-check, English exposition, literature search, new probability-table comparison and figure in this edition. The sole listed author is human. The archived verification evidence describes executed software checks. Independent human mathematical review and journal peer review remain pending.
