# A depth-size tradeoff for modular Frege refutations of the pigeonhole principle

This repository formalizes eight bounds from Ryan Kielhorn's [23 December 2026 preprint](https://doi.org/10.5281/zenodo.25571704). It uses the licensed version-one supplementary development, not extensions made after publication.

## Results and scope

For each prime p and fixed depth d >= 2, the main theorem gives a finite logarithmic lower bound and, for sufficiently large N, written refutation size larger than 2^{c N^{1/(6d-9)}} for some positive c depending on p and d. The bound applies to refutations of arbitrary subfamilies of the functional unary pigeonhole formula with N+1 pigeons and N holes, including ordinary unary PHP. The calculus permits reuse of preceding proof lines.

The entry also formalizes the explicit witness bound, the two-term finite surplus bounds in terms of written size and distinct named subtrees, and the three direct finite bounds of Proposition 8.1 for unary, heterogeneous injective binary row-code, and functional onto formulas under their stated hypotheses. The distinct-name measure is not the number of proof lines. These are bounds for the specified bounded-depth prime-modular Frege calculus, not arbitrary Frege, mixed-modulus systems, or P versus NP.

## Proof source and verification

The archive's licensed TheoremP proof source is ported to Lean's module system. The local ModTree, ModFrege and RankApprox modules independently formalize the mathematical calculus and polynomial/rank interfaces. The calculus follows M. Xiao's [arXiv:2612.22450v1, §2](https://arxiv.org/abs/2612.22450v1) and the conventions of the cited paper; the [historical Lean declaration interface](https://github.com/CAIMEOX/AC0P-Frege/tree/28f4fcd20026866803f4dd465e23a21c1c88f4e0/lean) is mathematical background, not a solution dependency. No external AC0P-Frege source or compiled proof library is included.

Legacy alternate commands outside the original eight-endpoint proof dependency closure are omitted. The published theorem statements are unchanged. One internal wide-reader proof was refactored into generic helper lemmas to remove an independent checker reduction bottleneck without changing the mathematics or checker configuration. The source hashes and compatibility records document the port and proof refactor.

FregeChallenge.lean contains the mathematical statement surface and eight intentional proof holes. FregeSolution.lean proves the corresponding declarations and does not import the Challenge. The final local Lake build succeeded. A solution-only audit covered 13,721 local declarations in 395 modules and 8,502 theorem axiom dependencies, with no proof placeholders or nonstandard axioms. All eight named theorems use only propext, Classical.choice and Quot.sound. A separate structural comparison matched all eight theorem types and 71 public definition/type surfaces.

The final internal proof refactor was checked by all three stock kernels on the exact complete proof export. Lean, NanoDa and con-ron accepted it; con-ron checked 39,570 declarations. The supported local comparator export mode reached the kernel phase after statement and axiom comparison, but its isolated subprocess launcher was not available in the local environment. The separate stock replays are preflight evidence, not an official Palomar verdict.

## Reproduction

The pinned toolchain is Lean 4.36.0-rc2, with Mathlib at revision 69552756cd8a2d2d48763cf7279fd814d6a1224d.

```sh
lake exe cache get
lake build FregeChallenge FregeSolution
lake comparator --config comparator.json
```

## Attribution and AI disclosure

The original manuscript credits Ryan Kielhorn with research direction and coordination, and states that his direct role in mathematical derivations was limited. Fable 5.2 and Astra 6.3 were the primary mathematical and formal proof agents, with supporting contributions from Claude Opus 5.5 and GPT-based agents. Generative AI was also used in the manuscript and its revision. ChatGPT Dot and supporting ChatGPT agents, whose underlying model identities are not exposed, independently implemented the local mathematical interfaces, prepared the module port and carried out verification.

The mathematical antecedents of Xiao, Izgarshev, Riis, Pang and other authors are credited in the published paper and the formalization metadata. The published source is licensed CC BY 4.0; Mathlib and its dependencies retain their respective licenses. Machine verification is not an independent human referee decision.
