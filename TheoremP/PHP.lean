module

public import TheoremP.PropW

@[expose] public section

/-!
# The pigeonhole CNFs (paper §2.1)

Variables `x_{i,a}` for pigeons `i : Fin (N+1)` and holes `a : Fin N`, in Xiao's
literal type `ModFrege.Lit` (a variable with a sign) and CNF type `ModFrege.CNF`.
* `PHP N`: the pigeon clauses `⋁_a x_{i,a}` and the hole clauses `¬x_{i,a} ∨ ¬x_{i',a}`.
* `FPHP N`: `PHP N` plus the functional clauses `¬x_{i,a} ∨ ¬x_{i,a'}`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege Finset Classical

/-- The variables of `PHP^{N+1}_N`. -/
abbrev Var (N : ℕ) := Fin (N + 1) × Fin N

/-- The variables of pigeon `i`. -/
def pigeonVars {N : ℕ} (i : Fin (N + 1)) : Finset (Var N) := univ.image fun a => (i, a)

/-- The width-2 clause `¬x ∨ ¬y`. -/
def negPair {N : ℕ} (x y : Var N) : Finset (Lit (Var N)) := {(x, false), (y, false)}

def pigeonClauses (N : ℕ) : CNF (Var N) := {C | ∃ i, C = posClause (pigeonVars i)}
def holeClauses (N : ℕ) : CNF (Var N) :=
  {C | ∃ i i' a, i ≠ i' ∧ C = negPair (i, a) (i', a)}
def functionalClauses (N : ℕ) : CNF (Var N) :=
  {C | ∃ i a a', a ≠ a' ∧ C = negPair (i, a) (i, a')}

/-- `PHP^{N+1}_N`. -/
def PHP (N : ℕ) : CNF (Var N) := pigeonClauses N ∪ holeClauses N
/-- Functional `FPHP^{N+1}_N`. -/
def FPHP (N : ℕ) : CNF (Var N) := PHP N ∪ functionalClauses N

lemma PHP_subset_FPHP (N : ℕ) : PHP N ⊆ FPHP N := Set.subset_union_left

lemma negPair_card_le {N : ℕ} (x y : Var N) : (negPair x y).card ≤ 3 :=
  (card_insert_le _ _).trans (by simp)

end TheoremP
