# Version-one provenance

Public source: [DOI 10.5281/zenodo.25571704](https://doi.org/10.5281/zenodo.25571704), 23 December 2026.

The recorded original archive is modular-frege-supplement.zip. Its published MD5 is ae405ebec4f90997232799b85f89495e and its recomputed SHA-256 is 4790e2644018e05ad6c5ecff2f1875765f0658714401606d3bba065ce2cd8d12. The original source checksums refer to that unmodified archive.

The 383 licensed TheoremP modules are based on the published version-one supplementary code. An exact local dependency audit of all eight submitted endpoints identified 6,103 local declarations in 321 modules, with no references to the omitted legacy alternate declarations. A separate complete source-range and explicit-use audit found no retained references to the omissions. The omission ledger records the original command spans and their hashes without reproducing omitted proof bodies.

The port adds the required module headers, public imports and exposed public sections. The additional compatibility changes are a direct public Mathlib import, two exact theorem-name qualifications matching the historical resolution, visibility of an existing helper, and the equivalent historical type notation for an independently proved arithmetic lemma. One internal wide-reader theorem has an unchanged statement and an independently refactored proof that separates generic input, layout, and domain construction from the concrete network and restriction definitions. This avoids unnecessary reduction during independent kernel checking without changing its configuration. The reversible port audit confirms no unrecorded edits to the retained licensed source.

ModTree, ModFrege and RankApprox are independent local Lean implementations of the mathematical interfaces. Their mathematical background is the paper and M. Xiao, arXiv:2612.22450v1. No external AC0P-Frege implementation or compiled proof dependency is included. Lean and Mathlib remain pinned to the original versions.

The final local Lake build and full solution-only standard-axiom audit succeeded. The separate statement comparison matched all eight theorem types and 71 public mathematical definition/type surfaces. The stock direct verification kernels all accepted the exact final proof export; the official Palomar verdict remains separate. See VERIFICATION.md.
