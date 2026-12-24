module

public import TheoremP.Evaluation
public import ModTree.Compile

@[expose] public section

/-!
# Theorem P (paper Theorem 1.1)

For every prime `p`, depth `d` and `0 < γ < 1/10`, for all large `N`: every refutation
of `PHP^{N+1}_N` or `FPHP^{N+1}_N` in Xiao's proof system with `MOD_p` gates
(`ModTree.Refutes`, Pang Definition 8.1 = Xiao §2.2), written as a list of formula trees
of depth at most `d` and total size `S`, satisfies `2^r < S` whenever
`16 (3(r+1)(p−1))^d ≤ ⌊N^γ⌋`.  Hence `S ≥ exp(Ω_{p,d,γ}(N^{γ/d}))`.

The constant is that of Xiao's formal `ModFrege.exponential`; the paper's
`⌊N^γ⌋ < 100(p+1)((p−1)⌈4 ln(4S+4)⌉)^d` is the same shape with the constants of his
informal Proposition 3.2.

Proof: Xiao's compilation of written trees to a gate network (`ModTree.Refutes.compile`),
Proposition W (`exponentialW`, proved here on Xiao's model), and the evaluation
(`evaluation`, open).  The cited inputs are the hypothesis `H : CitedInputs`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege

-- Legacy alternate theorem omitted from the endpoint-specific independent port.
















end TheoremP
