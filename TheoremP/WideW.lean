module

public import TheoremP.Substitution

@[expose] public section

/-! Data predicates retained from the licensed supplement. Legacy model-based proofs are omitted in this endpoint-specific independent port. -/





















noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module

variable {p D d ℓ : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}

/-- Each clause is narrow (width `≤ w`) and killed, or wide, positive and totally summed. -/
def SatisfiesWw (A : Action σ U D) (w : ℕ) (F : CNF σ) : Prop :=
  ∀ C ∈ F, (C.card ≤ w ∧ ∀ ξ ∈ U, A.ev (violation p C) ξ = 0) ∨
    ∃ T : Finset σ, C = posClause T ∧ ∀ ξ ∈ U, A.ev ((∑ x ∈ T, X x) - 1) ξ = 0

lemma SatisfiesW.toWw {A : Action σ U D} {F : CNF σ} (h : SatisfiesW A F) :
    SatisfiesWw A 3 F := h

-- Legacy alternate theorem omitted from the endpoint-specific independent port.









































































/-- A Definition W evaluation of `F` through degree `D`, with narrow clauses up to width `w`. -/
structure WEvalw (p : ℕ) [Fact p.Prime] {σ : Type} (F : CNF σ) (D w : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (ZMod p) V]
  [fd : FiniteDimensional (ZMod p) V]
  U : Submodule (ZMod p) V
  A : Action σ U D
  nonzero : U ≠ ⊥
  dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U
  sat : SatisfiesWw A w F

attribute [instance] WEvalw.acg WEvalw.mod WEvalw.fd

/-- A `WEval` is a `WEvalw` at width 3. -/
def WEval.toWw {F : CNF σ} (E : WEval p F D) : WEvalw p F D 3 where
  V := E.V
  U := E.U
  A := E.A
  nonzero := E.nonzero
  dim := E.dim
  sat := E.sat.toWw

-- Legacy alternate theorem omitted from the endpoint-specific independent port.





open Subst in
/-- **Theorem C into width-`w` targets.**  As `WEval.pullback`, with narrow target clauses of
width up to `w`.  The source's own clause widths play no role. -/
def WEvalw.pullback {σ' : Type} [Finite σ'] {F : CNF σ} {w₀ : ℕ} (E : WEvalw p F D w₀)
    {F' : CNF σ'} (w : ℕ) (s : σ' → MvPolynomial σ (ZMod p)) {k e D' : ℕ}
    (hs : ∀ y, (s y).totalDegree ≤ k) (he : e ≤ D)
    (hbool : ∀ y, RKill E.A e (s y ^ 2 - s y)) (hD1 : k * D' ≤ D)
    (hD2 : k * (D' - 2) + e ≤ D)
    (hsat : ∀ C ∈ F', (C.card ≤ w ∧ Killed E.A (bind₁ s (violation p C))) ∨
      ∃ T : Finset σ', C = posClause T ∧ Killed E.A (bind₁ s ((∑ x ∈ T, X x) - 1))) :
    WEvalw p F' D' w where
  V := E.V
  U := E.U
  A := pullAction E.A s hs he hbool hD1 hD2
  nonzero := E.nonzero
  dim := E.dim
  sat := hsat

end TheoremP
