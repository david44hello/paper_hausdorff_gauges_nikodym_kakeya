<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the statements.**

Three of the five statements are unconditional constructions. The other two assume Lewko’s sharp Kakeya maximal inequality. This external result is not proved here. There are no added axioms.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Proofs in the library | Passed |
| nanoda | Exported proofs of the five comparison results | Passed |
| Comparator | The five proved theorems match their stated declarations | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hausdorff_gauges_nikodym_kakeya/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# One Infinite Sum Decides How Small a Set Containing Punctured Planes through Every Point Can Be

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya).

**Five comparison statements cover Theorems 1.1 and 1.2.** The combined dichotomy and two-sided bounds take M. Lewko’s sharp logarithmic Kakeya maximal inequality as an explicit input in dimension one more than the codimension. Its proof is not formalized here. See [the input](Gauges/Inputs/Published.lean) and the [independent source](https://github.com/mrklwk/kakeya-sharp/blob/35867137a614119f4f5a1c85683a72518a91b332/Solution.lean).

## What the sum decides

Write n = d + k, with k the plane dimension and d the codimension, both positive. A gauge h is finite, positive and nondecreasing on positive radii, tends to zero at zero and has h(0) = 0. It charges h(r) to a piece of diameter r.

For each integer j ≥ 0, take the allowed diameters r with 2^j ≤ log₂(1/r) < 2^(j+1). Multiply the supremum of (rⁿ/h(r))^(1/d) on this band by 2^j, taking an empty supremum to be zero. Add these terms to get S(D). Theorem 1.1 uses all diameters in (0, 1/2].

- **Theorem 1.1** shows that if the sum converges, a set of σ-finite h-Hausdorff measure meets every k-plane through almost every base point in zero k-volume. For lines, in almost every direction every parallel line meets the set in zero length. These conclusions use Lewko’s estimate. If the sum diverges, a single Fσ set of zero h-Hausdorff measure and zero Lebesgue volume contains a punctured k-plane through every point. In the line case a compact set of zero h-Hausdorff measure contains a unit segment in every direction.
- **Theorem 1.2** uses two compact classes. In the first, through every point of the unit cube there is a k-plane whose intersection with the compact set inside the open ball of radius 10√n about that point has k-volume at least one. For k = 1 the second class consists of compact sets containing a unit segment in every direction. For each class and each nonempty set D of sufficiently small positive diameters, take the infimum over all members and all their countable open-ball covers with diameters in D. The result lies between two positive dimensional multiples of S(D) to the power −d. An infinite sum gives infimum zero. The lower bound uses Lewko’s estimate and applies to countable covers by arbitrary bounded sets with diameters in D or zero. The upper bound uses finite covers by open balls. For every 0 < H < S(D), the choice of compact set may depend on h, D and H, with cost at most C/H^d.

The five [comparison statements](RegistryChallenge.lean) are `theorem_one`, `dimension_constants`, `punctured_example`, `compact_example` and `upper_costs`. The last three state the construction results separately without Lewko’s estimate. The library proves Lemma 3.1, the series test for logarithmic gauges, and the integral criterion for a monotone ratio independently of that estimate. It also proves Lemma 2.1, the exact logarithmic threshold for punctured planes, and the single-diameter bounds assuming Lewko’s inequality. These further results are listed in the [claim map](CLAIM_MAP.tsv) and explained in the [proof guide](WHAT_TO_READ.md). They are outside the five-statement comparison.

## How to verify

With Elan, Python 3 and the pinned Lean and Mathlib versions, run the following from this directory.

```sh
./scripts/check.sh
lake comparator
lake comparator --paranoid
```

The script checks the manifest, builds the modules and compares Lean’s axiom reports with the recorded results. The comparison checks the types and proofs of the five named results. The comparison questions have open bodies by design. The proof modules are imported through [RegistrySolution](RegistrySolution.lean).

## Sources and rights

The planar series criterion and the allocation idea are due to [ProgramComputer](https://doi.org/10.5281/zenodo.25606067). The [maximal inequality](https://github.com/mrklwk/kakeya-sharp/blob/35867137a614119f4f5a1c85683a72518a91b332/Solution.lean) is due to M. Lewko. The [local smoothing library](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI) supplies parts of the projective and tube estimates.

Copyright (C) Dave Goel 2026–now. The new Lean sources and documentation in this submission are licensed under [CC-BY-NC-SA-4.0](../LICENSE). See [NOTICE](../NOTICE). The cited source excerpts retain their own terms. The license text is in the third_party folder.
