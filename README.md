# Random Tree Balance with Heterogeneous Leaf Abundances: Limit Laws and Sharp Inverse-Moment Thresholds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727362.svg)](https://doi.org/10.5281/zenodo.24727362)

## Abstract

Consider the entropy-based balance index of a rooted full binary tree when a prescribed abundance vector is assigned uniformly to its leaves. Under the uniform labelled tree law, the scaled abundance-weighted mean depth converges along every coordinatewise convergent sequence of ranked shares. The limit combines the area and sampled heights of one Brownian excursion. If exactly $k$ leaves exhaust the limiting mass, inverse moments converge below order $2k$ and diverge at and above it. Any diffuse mass, or infinitely many positive limiting shares, yields convergence of all fixed inverse moments. We derive the finite law of the span of marked leaves, identify a dispersion criterion for Yule fluctuations, and give exact finite distributions. For equal weights we recover the reciprocal-area law and certify the largest and second-largest Jensen gaps at 54 and 53 leaves.

KJye Wang · **Preprint — Version 0.1** · [Read the paper](manuscript/manuscript.pdf)

## Results and materials

| Part of the paper | Contents |
| --- | --- |
| §1 | Sampling models, exchangeability and the entropy/path-length identity |
| §2 | Marked excursion limit, finite span law, sharp moment threshold and a logarithmically divergent critical example |
| §3 | Reciprocal-area law, moment coefficients and quantiles, global finite and analytic Jensen-gap certificate |
| §4 | Yule depth dispersion, transferred QuickSort fluctuations and mean corrections |
| §5 | Exact PDA and Yule probability recurrences, support, endpoint masses and 100-leaf distributions |
| §6 | Reproducibility, external inputs and AI use |

The index is due to Lemant et al. The classical Sackin limits are due to earlier work on path length. Scott Schubr's public equal-weight result establishes the sharp 54-leaf maximum, inverse-moment convergence and Airy coefficient. The contribution on heterogeneous abundances uses uniform assignment conditional on the tree. [Literature and overlap](verification/literature.md)

## Reproduce the results

The probability and interval-arithmetic programs use the Python 3 standard library. Run from the repository root.

```sh
python3 -B computation/verify_marked.py
python3 -B computation/verify_finite_law.py
python3 -B computation/check_pmf.py
python3 -B computation/check_moments.py
python3 -B computation/sharp_small.py
python3 -B computation/certify_gap.py
Rscript computation/airy_quantiles.R
```

The exact ranking through 199 is the slowest command. To inspect a different leaf count or an atom-boundary quantile, run e.g. `python3 -B computation/finite_law.py 6 --model yule --full --quantile 1/2`. The archived [integer table](certificates/pmf-100.json) contains the full two-model law for 100 leaves. With Matplotlib installed, regenerate the vector figure with `python3 computation/draw_cdf.py`. The quantile check uses base R. [Computational results](verification/computational_report.md)

Tectonic downloads its standard TeX resources on first use. Run `sh manuscript/build.sh` to generate [the manuscript](manuscript/manuscript.pdf). With elan and the pinned Lean toolchain available, run `sh formalization/verify.sh` to build the imported modules and execute the axiom audit. Links to the precise declarations, theorem hypotheses, written proofs, finite checks and external limits are in the [theorem map](verification/theorem_mapping.md). [Source provenance](verification/provenance.md)

## Citation

KJye Wang. *Random Tree Balance with Heterogeneous Leaf Abundances: Limit Laws and Sharp Inverse-Moment Thresholds*. Preprint, Version 0.1. See [CITATION.cff](CITATION.cff).

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Random Tree Balance with Heterogeneous Leaf Abundances: Limit Laws and Sharp Inverse-Moment Thresholds* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727362) · [All versions](https://doi.org/10.5281/zenodo.24727361) · [Archived files](https://zenodo.org/records/24727362)
