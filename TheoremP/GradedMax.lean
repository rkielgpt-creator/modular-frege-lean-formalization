module

public import TheoremP.GradedWindow

@[expose] public section

/-! A maximal additive dimension score leaves a large reusable space. -/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule Finset
variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {E : System p σ V}

lemma complement_in (U B : Submodule (ZMod p) V) :
    ∃ Y ≤ U, Disjoint Y B ∧ finrank (ZMod p) Y = gap U B := by
  obtain ⟨C,hC⟩ := (U ⊓ B).exists_isCompl
  refine ⟨U ⊓ C, inf_le_left, ?_, ?_⟩
  · exact Submodule.disjoint_def.mpr fun x hx hb =>
      Submodule.disjoint_def.mp hC.disjoint x ⟨hx.1,hb⟩ hx.2
  · have h := finrank_sup_add_finrank_inf_eq (U ⊓ C) (U ⊓ B)
    have he : (U ⊓ C) ⊔ (U ⊓ B) = U := by
      rw [inf_sup_assoc_of_le C (show U ⊓ B ≤ U from inf_le_left),
        sup_comm C, hC.sup_eq_top, inf_top_eq]
    have hd : Disjoint (U ⊓ C) (U ⊓ B) := hC.disjoint.symm.mono_left inf_le_right
    rw [he, hd.eq_bot, finrank_bot] at h
    unfold gap
    omega

theorem makeWindow {D η H κ : ℕ} (hc : Control E D η H κ) :
    ∃ W Z, GoodWindow E D η H W Z := by
  classical
  let _ : Finite V := Module.finite_of_finite (ZMod p)
  let _ : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (SetLike.coe : Submodule (ZMod p) V → Set V) SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule (ZMod p) V)
  obtain ⟨U,hU,hdis,hu⟩ := complement_in (E.A 0) (E.R D)
  let sc := fun Y : Submodule (ZMod p) V =>
    2 * (finrank (ZMod p) Y : ℤ) - (finrank (ZMod p) (E.expand η Y) : ℤ)
  obtain ⟨W,hw,hm⟩ := exists_max_image ((univ : Finset (Submodule (ZMod p) V)).filter
    (fun Y => Y ≤ U)) sc ⟨U, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  have hwu := (mem_filter.mp hw).2
  let Z := E.expand η W
  have he {Y : Submodule (ZMod p) V} (hy : Y ≤ E.A 0) : E.expand η Y ≤ E.A η := by
    refine sup_le (E.sub _) (iSup_le fun f => ?_)
    rintro _ ⟨v,hv,rfl⟩
    simpa only [zero_add] using E.raiseA f.property (hy hv)
  have hs : W ≤ E.A 0 := hwu.trans hU
  have hmapping {f : Poly p σ} (hf : f.totalDegree ≤ η) : W.map (E.ev f) ≤ Z :=
    le_sup_of_le_right (le_iSup (fun a : {g : Poly p σ // g.totalDegree ≤ η} =>
      W.map (E.ev a.val)) ⟨f,hf⟩)
  have hz : E.R η ≤ Z := le_sup_left
  have heU : E.R η ≤ E.expand η U := le_sup_left
  have hsum : 3 * H + 5 * gap Z (E.R η) ≤ 10 * finrank (ZMod p) W := by
    have hc0 := hc.base
    rw [← hu] at hc0
    have ht := (Nat.mul_le_mul_left 5 (gap_mono (B := E.R η) (he hU))).trans hc.top
    have h := hm U (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
    change 2 * (finrank (ZMod p) U : ℤ) - (finrank (ZMod p) (E.expand η U) : ℤ) ≤
      2 * (finrank (ZMod p) W : ℤ) - (finrank (ZMod p) Z : ℤ) at h
    unfold gap at ht ⊢
    rw [inf_eq_right.mpr heU] at ht
    rw [inf_eq_right.mpr hz]
    have := Submodule.finrank_mono hz
    omega
  refine ⟨W,Z,hs,hdis.mono_left hwu,by omega,?_,he hs,hz,by omega,hmapping,?_⟩
  · intro x hx
    apply hmapping (f := 1) (by simp)
    exact ⟨x,hx,by simp⟩
  · intro B C hr hf
    have hb := hm (W ⊓ B) (mem_filter.mpr ⟨mem_univ _,inf_le_left.trans hwu⟩)
    have hi : E.expand η (W ⊓ B) ≤ Z ⊓ C := by
      refine le_inf (sup_le hz (iSup_le fun f => ?_)) (sup_le hr (iSup_le fun f => hf _ f.property))
      exact (map_mono inf_le_left).trans (hmapping f.property)
    have := Submodule.finrank_mono hi
    unfold sc at hb
    change 2 * (finrank (ZMod p) ↥(W ⊓ B) : ℤ) - (finrank (ZMod p) (E.expand η (W ⊓ B)) : ℤ) ≤
      2 * (finrank (ZMod p) W : ℤ) - (finrank (ZMod p) Z : ℤ) at hb
    unfold gap
    omega
end TheoremP.Graded
