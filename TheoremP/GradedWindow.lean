module

public import TheoremP.GradedSystem

@[expose] public section

noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule

variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] (E : System p σ V)

def System.expand (η : ℕ) (W : Submodule (ZMod p) V) : Submodule (ZMod p) V :=
  E.R η ⊔ ⨆ f : {f : Poly p σ // f.totalDegree ≤ η}, W.map (E.ev f.val)

structure GoodWindow (D η H : ℕ) (W Z : Submodule (ZMod p) V) : Prop where
  sub : W ≤ E.A 0
  disj : Disjoint W (E.R D)
  big : H ≤ 4 * finrank (ZMod p) W
  incl : W ≤ Z
  top : Z ≤ E.A η
  extra : E.R η ≤ Z
  upper : gap Z (E.R η) ≤ 2 * finrank (ZMod p) W
  mapping : ∀ {f : Poly p σ}, f.totalDegree ≤ η → W.map (E.ev f) ≤ Z
  compare : ∀ B C : Submodule (ZMod p) V, E.R η ≤ C →
    (∀ f : Poly p σ, f.totalDegree ≤ η → (W ⊓ B).map (E.ev f) ≤ C) →
    gap Z C ≤ 2 * gap W B

end TheoremP.Graded
