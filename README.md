# One Infinite Sum Decides How Small a Set Containing Punctured Planes through Every Point Can Be

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/QXVHV.KWZXC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25700748  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25672151

## Abstract

A gauge h measures a set in ℝ^n through covers in which a piece of diameter r costs h(r). For 1 ≤ k < n we determine the gauges for which a set of zero h-measure can contain, for every point x of ℝ^n, an affine k-plane through x with only the point x removed. This is possible exactly when an explicit series formed from h diverges. When the series converges, sets of σ-finite h-measure are already too small in a much stronger sense: for almost every point x, every k-plane through x meets the set in zero k-volume. For the gauges r^n (log(1/r))^a (log log(1/r))^b, zero measure is possible exactly when a < n − k, or a = n − k and b ≤ n − k. For lines, we extend the series criterion for planar Kakeya sets to every dimension. We also consider compact Kakeya sets, and compact sets that contain, for each point of the unit cube, at least one unit of k-volume of some k-plane through that point, within distance 10√n of it. For each of these two classes we find, up to factors depending only on n, the least cost of a cover by balls whose diameters come from a prescribed set of small numbers; here the covered set may be chosen to suit these diameters. The lower bounds rest on Lewko's sharp Kakeya maximal inequality, in dimension n − k + 1. The constructions choose in monotone order the places at which the binary digits of the slope are focused, and this lets planes pass through every required point.

## Lean 4 Formalization

Lean 4 and nanoda checked the proofs, and `lake comparator` checked that the five proved theorems match their stated declarations. The [Lean 4 formalization](lean/README.md) covers both main theorems (Theorems 1.1 and 1.2) via five compared statements: three unconditional constructions and two results taking Lewko’s sharp Kakeya maximal inequality as an explicit input. The inequality is not proved here; its [separate Lean proof](https://github.com/mrklwk/kakeya-sharp/blob/35867137a614119f4f5a1c85683a72518a91b332/Solution.lean#L35-L43) is available in the cited repository. There are no added axioms.

- Lean 4 source: https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya/tree/main/lean
- Proof guide & claim map: [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)

## Contents

- `paper/hausdorff_gauges_nikodym_kakeya_v2.pdf`: the paper (v2, 8 pages).
- `paper/hausdorff_gauges_nikodym_kakeya_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`, `lean/RegistryChallenge.lean`, `lean/RegistrySolution.lean`).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: repository and third-party license notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 01:20:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981770** (`2026-12-27 01:36:41 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hausdorff_gauges_nikodym_kakeya/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 00:10:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981910** (`2026-12-28 00:15:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
