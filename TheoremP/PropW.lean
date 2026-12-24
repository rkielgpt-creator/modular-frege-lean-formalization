module

public import ModFrege.Lower

@[expose] public section

/-! Data predicates retained from the licensed supplement. Legacy model-based proofs are omitted in this endpoint-specific independent port. -/


















noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module

variable {p D d ℓ : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}

/-- The all-positive clause on a set of variables. -/
def posClause (T : Finset σ) : Finset (Lit σ) := T.image fun x => (x, true)

/-- Each clause is narrow and killed (Xiao's hypotheses), or wide, positive and totally
summed (linear totality). -/
def SatisfiesW (A : Action σ U D) (F : CNF σ) : Prop :=
  ∀ C ∈ F, (C.card ≤ 3 ∧ ∀ ξ ∈ U, A.ev (violation p C) ξ = 0) ∨
    ∃ T : Finset σ, C = posClause T ∧ ∀ ξ ∈ U, A.ev ((∑ x ∈ T, X x) - 1) ξ = 0

-- Legacy alternate theorem omitted from the endpoint-specific independent port.















































































end TheoremP
