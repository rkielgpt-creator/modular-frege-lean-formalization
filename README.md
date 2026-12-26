# A depth-size tradeoff for modular Frege refutations of the pigeonhole principle

Expanded formalization prepared for official verification, covering additional results of Ryan Kielhorn's [23 December 2026 preprint](https://doi.org/10.5281/zenodo.25571704). The original eight registered theorem statements are preserved unchanged. The additional proofs formalize mathematical statements and substantial deductions already present in that paper, rather than extensions obtained in later research.

## Results and scope

The main result gives an explicit finite written-size bound for refutations of any subfamily of the unary functional pigeonhole formula in the specified bounded-depth prime-modular Frege calculus. It includes ordinary unary pigeonhole formulas and allows unrestricted reuse of preceding proof lines. For each fixed prime p and depth d >= 2, sufficiently large N requires written refutation size S > 2^{c N^{1/(6d-9)}} for a positive constant c depending on p and d. The finite theorem gives the explicit logarithmic inequality, with constants uniform in the refuting script and the clause subfamily. The formalization also covers the manuscript's surplus tradeoff, the count of distinct canonical subtree names (not proof lines), the growing-depth consequence, the one-way explicit-cedent parity-calculus translation, the board bound, direct unary and injective row-code estimates, and substantial asymptotic consequences. The functional onto lower bound retains the surplus prime-power and board-size conditions of the paper. When p does not divide the surplus B, the full functional onto formula has a depth-two refutation of written size O((N+B)^2 N^2 (2N+B)), in particular O(N^5) for B=1.

Appendix C establishes a cost limitation of a particular support-family encoding method. Set t=6(r+1), k=2^20 t. When n is polynomially bounded in t, n>=2^269 t^2, 1<=b<=n, 1<=M/n<=2^(-42)t and D>=2k, for sufficiently large t there is a collection of disjunctions of negated bottom disjunctions of total written size at most 2^r. For every pair of genuine successive matching restrictions from the (2M+b) by 2M board leaving M and then n columns, some retained list, in every ordering of its terms, gives at least (n/3)^k distinct supports of size k in the specified capped support family. Their weight is at least one. The original query and saturation policies are proved empty for the construction; the independent comparator statement uses that exact equivalent policy. This is a theorem about the specified support family, not a general Frege lower bound. Neither the manuscript nor this formalization resolves P versus NP or claims a result for arbitrary or mixed-modulus Frege systems.

## Verification status

The original pinned source was rebuilt, and the 39 direct-source continuation modules underlying the expanded mathematical statements have successful kernel checks. An integrated module-system build of the expanded package succeeded in 7457 jobs. The Solution-only audit covers 431 local imported modules, 14,522 declarations and 9,106 theorems, and all 25 independent endpoints depend only on propext, Classical.choice and Quot.sound. The audit identifies nine Lean-generated constructor-index execution helpers from compiler metadata and checks 947,989 logical dependency edges, none using those helpers. No local axiom, unproven placeholder or Challenge import was detected in the Solution.

The ordinary local isolated Comparator could not launch on this host. The supported stock export-input mode completed its exact theorem-type, dependent-definition and permitted-axiom comparisons and reached the isolated kernel phase. That subprocess failed to launch because this host disallows the required network namespace. The exact local exported solution independently passed the stock Lean, con-ron and NanoDa kernels. The local direct stock-kernel replay is recorded separately in `provenance/EXTENSION-INTEGRATED-VERIFICATION.json`. The original public registration remains intact; this is not an asserted new acceptance. The ordinary official Palomar workflow must complete on the final exact submission commit.

The independent statement modules import no solution modules. The Challenge contains intentional proof holes only for the independent statement surface. The Solution uses the mathematical proof imports. The exact previous source and verification records are retained separately under provenance. Expanded local proof records and the manuscript coverage crosswalk are also provided there.

## Reproduction and complete verification

The pinned toolchain is Lean 4.36.0-rc2, with Mathlib at revision 69552756cd8a2d2d48763cf7279fd814d6a1224d.

```sh
lake exe cache get
lake build FregeChallengeFullV2 FregeSolutionFullV2
audit_tmp=$(mktemp --suffix=.lean)
cp audit/SolutionAudit.lean.txt "$audit_tmp"
lake env lean "$audit_tmp"
rm -f "$audit_tmp"
lake comparator --config comparator.json
```

The audit runner is preserved as exact text to distinguish it from the mathematical module sources; the exact checked status and limitations are in the provenance file. The ordinary Palomar verification process remains authoritative for a registry decision. Source text identity checks and direct builds alone do not replace the integrated semantic comparison or stock-kernel checks.

## Attribution and AI disclosure

The original manuscript credits Ryan Kielhorn with research direction and coordination and states that his direct role in mathematical derivations was limited. Fable 5.2 and Astra 6.3 were primary mathematical and formal proof agents, with supporting contributions from Claude Opus 5.5 and GPT-based agents; generative AI was also used in manuscript development and revision. The original registry preparation and expanded formalization use ChatGPT Dot and supporting ChatGPT agents, with underlying model identities not exposed, for mathematical implementation, additional proof coverage, compatibility and verification. The expanded work formalizes deductions and the Appendix C limit already in the December 23 manuscript.

The calculus follows M. Xiao, *Exponential lower bounds for AC0[p]-Frege on Tseitin formulas*, [arXiv:2612.22450v1, Section 2](https://arxiv.org/abs/2612.22450v1), and the conventions of the cited paper. The [historical Lean interface](https://github.com/CAIMEOX/AC0P-Frege/tree/28f4fcd20026866803f4dd465e23a21c1c88f4e0/lean) is mathematical background, not an external solution dependency. The parity comparison credits Mark D. Izgarshev, *Exponential lower bounds for the pigeonhole principle in syntactic AC0[2]-Frege at all constant depths*, 18 December 2026, [Zenodo 25365736](https://doi.org/10.5281/zenodo.25365736), Sections 2.1-2.3. The mathematical antecedents of Riis, Pang and other authors are credited in the published paper and original formalization metadata. The published source is licensed CC BY 4.0. Mathlib and its dependencies retain their licenses. Machine verification is not an independent human referee judgment.
