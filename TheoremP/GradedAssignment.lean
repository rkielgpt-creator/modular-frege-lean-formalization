module

public import TheoremP.GradedWindow

@[expose] public section
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset

variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d : ℕ}

structure Assignment (G : Net p σ ι d) (t Δ : ℕ) where
  B : ι → Poly p σ
  deg : ∀ i, (B i).totalDegree ≤ Δ
  bit : ∀ i, Boolean (B i)
  atom : ∀ {i x}, G.atGate i = .input x → B i = X x
  neg : ∀ {i j}, G.atGate i = .neg j → B i = 1-B j
  md : ∀ {i a s}, G.atGate i = .md a s → B i = modPoly a s B
  disj : ∀ {i s}, G.atGate i = .dis s →
    ∃ (a : ℕ) (c : Fin t → ↥s → ZMod p), rate p t * a ≤ Δ ∧
      (∀ j : ↥s, (ModFrege.sub B s j).totalDegree ≤ a) ∧
      B i = 1 - approx (ModFrege.sub B s) c

def Assignment.Test {G : Net p σ ι d} {t Δ : ℕ} (M : Assignment G t Δ)
    (E : System p σ V) (i : ι) : Submodule (ZMod p) V :=
  match G.atGate i with
  | .dis s => E.Bad (ModFrege.sub M.B s) (1-M.B i) (2*Δ)
  | _ => ⊤

end TheoremP.Graded
