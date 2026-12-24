module

public import ModTree.Compile
public import ModFrege.Lower
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Filtered polynomial representations and numerical data at a base level. -/
noncomputable section

namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module

structure System (p : ℕ) [Fact p.Prime] (σ V : Type) [AddCommGroup V] [Module (ZMod p) V] where
  A : ℕ → Submodule (ZMod p) V
  R : ℕ → Submodule (ZMod p) V
  ev : Poly p σ →ₐ[ZMod p] Module.End (ZMod p) V
  monoA : Monotone A
  monoR : Monotone R
  sub : ∀ i, R i ≤ A i
  raiseA : ∀ {i j : ℕ} {f : Poly p σ} {v : V}, f.totalDegree ≤ j → v ∈ A i → ev f v ∈ A (i+j)
  raiseR : ∀ {i j : ℕ} {f : Poly p σ} {v : V}, f.totalDegree ≤ j → v ∈ R i → ev f v ∈ R (i+j)
  cube : ∀ f, (∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → eval x f = 0) → ev f = 0

variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable (E : System p σ V)

def System.Input (F : CNF σ) : Prop :=
  ∀ C ∈ F, ∀ (u : ℕ), 1 ≤ u → ∀ (v : V), v ∈ E.A 0 →
    ∀ z : Poly p σ, z.totalDegree ≤ u →
      (∀ l ∈ C, E.ev (z * litVal p l) v ∈ E.R (2*u)) →
      E.ev z v ∈ E.R (4*u)

structure Control [FiniteDimensional (ZMod p) V] (D η H κ : ℕ) : Prop where
  pos : 0 < H
  base : 9 * H ≤ 10 * gap (E.A 0) (E.R D)
  top : 5 * gap (E.A η) (E.R η) ≤ 6 * H
  loss : ∀ s ≤ D, gap (E.A s ⊓ E.R D) (E.R s) ≤ κ

def System.Bad {J : Type} (g : J → Poly p σ) (P : Poly p σ) (s : ℕ) : Submodule (ZMod p) V :=
  ⨅ j, (E.R s).comap (E.ev (P * g j))

end TheoremP.Graded
