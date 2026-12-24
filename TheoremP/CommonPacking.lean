module

public import TheoremP.CommonEndpoints

@[expose] public section
/-!
Realize the first two stages of Light.common_board as one actual matching
restriction. The matching used at the second stage can create extra hits.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded.Tail Switch
variable {a b m n k : ℕ}

lemma restricts_match {X U : Finset (Fin (a+b))} {Y V : Finset (Fin a)}
    {F : Finset (E (a+b) a)} (h : Light.Restricts X Y k F U V) :
    IsMatching F ∧ F ⊆ X ×ˢ Y ∧ U = X \ F.image Prod.fst ∧ V = Y \ F.image Prod.snd := by
  induction h with
  | zero => simp [IsMatching]
  | @next X Y k F U V e he _ ih =>
    obtain ⟨hM,hf,hu,hv⟩ := ih
    have sep (f) (h : f ∈ F) : f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hf h)
      exact ⟨(mem_erase.mp h₁).1,(mem_erase.mp h₂).1⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
      · exact iff_of_true rfl rfl
      · exact iff_of_false (sep y hy').1.symm (sep y hy').2.symm
      · exact iff_of_false (sep x hx').1 (sep x hx').2
      · exact hM _ hx' _ hy'
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact he
      · obtain ⟨h₁,h₂⟩ := mem_product.mp (hf hx)
        exact mem_product.mpr ⟨(mem_erase.mp h₁).2,(mem_erase.mp h₂).2⟩
    · rw [hu,image_insert]
      ext i
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    · rw [hv,image_insert]
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto

lemma enum_map {α : Type} {X : Finset α} (h : X.card = k) :
    univ.map (enumerate h) = X := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact enumerate_mem h i
  · rw [card_map,card_univ,Fintype.card_fin,h]

lemma pack {F : Finset (E (a+b) a)} (hF : IsMatching F)
    {U : Finset (Fin (a+b))} {V : Finset (Fin a)}
    (hu : U ⊆ (ends F).1) (hv : V ⊆ (ends F).2)
    (he : ((ends F).1 \ U).card = ((ends F).2 \ V).card)
    (hU : U.card = m+b) (hV : V.card = m) :
    ∃ ρ : Last a m b, F ⊆ ρ.fixed ∧ univ.map ρ.row = U ∧ univ.map ρ.col = V := by
  let u := enumerate he
  let v := enumerate (show ((ends F).2 \ V).card = ((ends F).2 \ V).card from rfl)
  let Q := footprint u v
  have hQ : IsMatching Q := by
    intro e he f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact u.injective.eq_iff.trans v.injective.eq_iff.symm
  have qr : Q.image Prod.fst = (ends F).1 \ U := by
    rw [show Q = footprint u v from rfl,footprint,image_image]
    change univ.image (⇑u) = _
    rw [← map_eq_image]
    exact enum_map he
  have qc : Q.image Prod.snd = (ends F).2 \ V := by
    rw [show Q = footprint u v from rfl,footprint,image_image]
    change univ.image (⇑v) = _
    rw [← map_eq_image]
    exact enum_map rfl
  have sep {e f} (he : e ∈ F) (hf : f ∈ Q) : e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
    have r := mem_image_of_mem Prod.fst hf
    have c := mem_image_of_mem Prod.snd hf
    rw [qr] at r
    rw [qc] at c
    exact ⟨row_iff.mp (mem_sdiff.mp r).1 e he, col_iff.mp (mem_sdiff.mp c).1 e he⟩
  have h : IsMatching (F ∪ Q) := by
    intro e he f hf
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hF e he f hf
    · exact iff_of_false (sep he hf).1 (sep he hf).2
    · exact iff_of_false (sep hf he).1.symm (sep hf he).2.symm
    · exact hQ e he f hf
  have hr : (ends (F ∪ Q)).1 = U := by
    change univ \ (F ∪ Q).image Prod.fst = U
    rw [image_union,qr]
    refine Eq.trans ?_ (Finset.sdiff_sdiff_eq_self hu)
    ext i
    simp only [ends,mem_sdiff,mem_union]
    tauto
  have hc : (ends (F ∪ Q)).2 = V := by
    change univ \ (F ∪ Q).image Prod.snd = V
    rw [image_union,qc]
    refine Eq.trans ?_ (Finset.sdiff_sdiff_eq_self hv)
    ext i
    simp only [ends,mem_sdiff,mem_union]
    tauto
  let ρ : Last a m b := {
    fixed := F ∪ Q
    valid := h
    row := enumerate hU
    col := enumerate hV
    row_free := fun i => row_iff.mp (hr.symm ▸ enumerate_mem hU i)
    col_free := fun j => col_iff.mp (hc.symm ▸ enumerate_mem hV j)
    rows := fun i hi => enumerate_onto hU (hr ▸ row_iff.mpr hi)
    cols := fun j hj => enumerate_onto hV (hc ▸ col_iff.mpr hj) }
  exact ⟨ρ,subset_union_left,enum_map hU,enum_map hV⟩

end TheoremP.Mobius.Common
