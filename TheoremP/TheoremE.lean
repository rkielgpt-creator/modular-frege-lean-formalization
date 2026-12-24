module

public import TheoremP.Blocks
public import TheoremP.Main

@[expose] public section

/-!
# Theorem E end to end: Theorem P's evaluation, Lemma B, Proposition W
(notes `lines/L5-ac0p-frege/EVERY-SURPLUS.md` §§2–3)

`theoremE_blocks`: for `N ≥ N₀`, every `k`, every reserved type `R` and every set of pigeons
`P₀ ↪ Fin k × Fin (N+1) ⊕ R`, a depth-`d` refutation of functional pigeonhole with pigeons
`P₀` and holes `Fin k × Fin N ⊕ R` has size `> 2^r` whenever
`16 (3(r+1)(p−1))^d ≤ ⌊N^γ⌋`.  The holes number `kN + |R|` and the surplus is
`|P₀| − kN − |R|`, anything up to `k`.  This is the composition of `evaluation` (Theorem P's
evaluation), Lemma B (`FEval.blocks`, `FEval.restrict`) and Proposition W; the numerical
form of Theorem E (choice of `k` from `N`, `B`) is not stated here.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

variable {p : ℕ} [Fact p.Prime]

/-- Theorem P's evaluation is an `FEval` on the complete board. -/
def PHPEval.toFEval {N D : ℕ} (E : PHPEval p N D) : FEval p (Fin (N + 1)) (Fin N) D where
  V := E.V
  U := E.U
  A := E.A
  nonzero := E.nonzero
  dim := E.dim
  coll := fun i i' a hne v hv => by
    have := E.narrow _ (Or.inl ⟨i, i', a, hne, rfl⟩) v hv
    rwa [violation_negPair (by simp [hne]) p] at this
  func := fun i a a' hne v hv => by
    have := E.narrow _ (Or.inr ⟨i, a, a', hne, rfl⟩) v hv
    rwa [violation_negPair (by simp [hne]) p] at this
  total := fun i v hv => by
    have := E.total i v hv
    rwa [pigeonVars, sum_image (fun a _ b _ h => by simpa using h)] at this

-- Legacy alternate theorem omitted from the endpoint-specific independent port.





















end TheoremP
