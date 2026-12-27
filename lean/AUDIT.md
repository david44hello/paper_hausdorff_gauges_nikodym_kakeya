# Kernel axiom audit

Lean checked 21 distinct declarations from `CLAIM_MAP.tsv` with `#print axioms`. See the map for each claim's scope.

Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Gauges.compact_example` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.digit_facts` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.dimension_constants` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.identity_converges` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.integral_criterion` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.kak_iff` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.lemma_four` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.lemma_three` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.log_criterion` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.log_punctured_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.mem_band_iff_logb` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.normalized_kak_nik` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.one_diameter` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.orthonormal_volume` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.power_diverges` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.punctured_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.punctured_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.punctured_iff_affine` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.shared_cutoff` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.theorem_one` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Gauges.upper_costs` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
