module

public import TheoremP.NetTiles

@[expose] public section
/-! A concrete repeated-board interpretation under cardinal inequalities. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common Light
variable {p a m n b k r t Δ : ℕ} {P Q : Type} [Fintype P] [Fintype Q]

lemma cover_copy {A U : Type} [Fintype A] [Fintype U] (e : A ↪ U)
    (hl : Fintype.card A ≤ Fintype.card P) (hu : Fintype.card P ≤ Fintype.card U) :
    ∃ f : P ↪ U, ∀ i, ∃ y, f y = e i := by
  let D := {y : U // y ∉ Set.range e}
  let rev : (A ⊕ D) ≃ U := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl D)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have hcard := Fintype.card_congr rev
  rw [Fintype.card_sum] at hcard
  let L := Fin (Fintype.card P - Fintype.card A)
  let alpha : P ≃ A ⊕ L := Fintype.equivOfCardEq (by simp [L]; omega)
  obtain ⟨beta⟩ : Nonempty (L ↪ D) := Function.Embedding.nonempty_of_card_le (by
    simp [L]; omega)
  let z := (Function.Embedding.refl A).sumMap beta
  refine ⟨(alpha.toEmbedding.trans z).trans rev.toEmbedding,?_⟩
  intro i
  obtain ⟨y,hy⟩ := alpha.surjective (.inl i)
  exact ⟨y,by change rev (z (alpha y)) = e i; rw [hy]; rfl⟩

theorem realize_tiles (p n b t Δ : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hq : k*(2*outer t n) ≤ Fintype.card Q)
    (hl : 2*outer t n+b ≤ Fintype.card P)
    (hp : Fintype.card P ≤ Fintype.card Q + k*b) :
    ∃ g : P × Q → Bool → Mark (2*outer t n+b) (2*outer t n), Realizes p n b t Δ g := by
  let a := 2*outer t n
  let z : Fin k := ⟨0,hk⟩
  let s := Fintype.card Q - k*a
  let j : Fin (a+b) ↪ TileIndex k (a+b) s :=
    ⟨fun i => .inl (z,i),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩
  have hq' : k*a ≤ Fintype.card Q := hq
  obtain ⟨fp,hf⟩ := cover_copy (P:=P) j (by rw [Fintype.card_fin]; exact hl)
    (by simp [TileIndex,s,Nat.mul_add]; omega)
  let fh : Q ≃ TileIndex k a s := Fintype.equivOfCardEq (by simp [TileIndex,s]; omega)
  exact ⟨fun y => tileMark (fp y.1) (fh y.2),fun K _ τ ρ =>
    tiled_system p K fp fh z hf τ ρ⟩

end TheoremP.Mobius.NetData
