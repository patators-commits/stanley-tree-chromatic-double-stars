# Stanley's Chromatic Symmetric Function Conjecture for All Trees of Diameter at Most 3 (`IsDoubleStar`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25647896.svg)](https://doi.org/10.5281/zenodo.25647896)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization proving Stanley's chromatic symmetric function tree conjecture for all trees of diameter `≤ 3` (`IsDoubleStar`) against arbitrary finite trees, using the exact `chromaticSymmetricCoeff` definition from Google DeepMind's `FormalConjectures/Arxiv/2609.13464/StanleyTreeConjecture.lean`.

## Key Mathematical Identity (`ExponentialDegreeMoment`)

While `2`-coloring bipartition profiles fail to distinguish double-stars from deeper trees (e.g. `S_{2,2}` and `P_6` share bipartition `(3, 3)`), we prove that the weighted `3`-coloring functional
$$J(X_T) = \sum_{\operatorname{supp}(m) \subseteq \{0,1,2\}} (1 + [m(0) = 1]) \cdot [m]\,X_T = 3 \cdot 2^{|V|-1} + \sum_{v \in V} 2^{\deg_T(v)}$$
holds for **every** finite tree $T$, and strict convexity of $d \mapsto 2^d$ uniquely characterizes the double-star degree multiset $\{a+1, b+1, 1, \dots, 1\}$ and induces an explicit graph isomorphism $T_1 \simeq_g T_2$.
