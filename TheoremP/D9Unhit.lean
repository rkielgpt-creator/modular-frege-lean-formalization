module

public import TheoremP.D9TwoFam

@[expose] public section

/-!
# Every term supplied to the D9 decoder has an original light graph

At depth above two, an odd child need not have a depth-one base.  Those
unused lists are now empty. We prove the unhit property for all remaining
base terms and all odd families before the second restriction. Consequently
each such C has both of the original degree bounds used in slot_row/slot_col.
Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes

variable {p d a b M n : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι]
variable (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M)

omit [LinearOrder ι] in
lemma live_bot_unhit {j : ι} (h : G.depth j = 1) (hl : ¬ DeadOR G g τ j) :
    j ∈ unhit G (mkG G g) τ.fixed := by
  refine mem_filter.mpr ⟨mem_univ _, h, Finset.disjoint_left.mpr ?_⟩
  intro e he hf
  obtain ⟨c, hc, he'⟩ := mem_biUnion.mp he
  have hm : LiveLit τ (NetData.mark G g c) := by
    by_contra h'
    exact hl ⟨c,hc,h'⟩
  exact Finset.disjoint_left.mp hm.2 hf he'

/-- The unhit index, including in the second (odd) branch. -/
theorem netBaseD_unhit (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    ∀ z ∈ netBaseD G g τ Hb j,
      ∃ i ∈ unhit G (mkG G g) τ.fixed, z = botBase G (mkT G g τ) Hb i := by
  intro z hz
  unfold netBaseD at hz
  split_ifs at hz with hj hdead h2
  · simp at hz
  · exact ⟨j, live_bot_unhit G g τ hj hdead, List.mem_singleton.mp hz⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    obtain ⟨ho, hl⟩ := mem_filter.mp ((Finset.mem_sort _).mp hc)
    obtain ⟨hmc, _, hpos, s', e'⟩ := mem_filter.mp ho
    have h1 : G.depth (base G c) = 1 := by
      have hlow := (stem_spec G c).lower
      dsimp only at hlow
      unfold children at hmc
      split at hmc <;> try contradiction
      rename_i s e
      have ht := G.lowerOr e _ hmc
      omega
    exact ⟨base G c, live_bot_unhit G g τ h1 hl, rfl⟩
  · simp at hz

/-- This property survives prefixes, singleton lists and extra diffuse terms. -/
theorem oddFN_unhit (r : ℕ) (i : ι) (q : ℕ) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    ∀ y ∈ Leaves.oddFN (2^r) (netBaseD G g τ Hb i) q,
      y.C = ∅ ∨ ∃ j ∈ unhit G (mkG G g) τ.fixed,
        y.C = CtR G (mkG G g) τ.fixed τ.row τ.col j := by
  intro Hb y hy
  rcases oddFN_C _ _ _ y hy with h | ⟨z, hz, he⟩
  · exact Or.inl h
  obtain ⟨j, hj, hj'⟩ := netBaseD_unhit G g τ Hb i z hz
  refine Or.inr ⟨j, hj, ?_⟩
  rw [he, hj', mkT_eq]
  rfl


/-- Maximum degrees of a diffuse set on both sides of the original M-board. -/
def DiffuseDeg (C : Finset (E (M+b) M)) : Prop :=
  (∀ x, ((TheoremP.Light.nbr C x univ).card : ℝ) ≤ (M:ℝ)/100) ∧
  (∀ y, ((TheoremP.Light.nbc C y univ).card : ℝ) ≤ (M:ℝ)/100)

lemma diffuseDeg_of_denseV (J : Finset (E (M+b) M)) :
    DiffuseDeg (b := b) (Leaves.termOf J (denseV J)).C := by
  let C := (Leaves.termOf J (denseV J)).C
  have hsub : C ⊆ J := filter_subset _ _
  constructor
  · intro x
    by_contra! h
    have hne : 0 < (TheoremP.Light.nbr C x univ).card := by
      exact_mod_cast (show (0:ℝ) < ((TheoremP.Light.nbr C x univ).card : ℝ) from
        lt_of_le_of_lt (by positivity) h)
    have hs : TheoremP.Light.nbr C x univ ⊆ TheoremP.Light.nbr J x univ :=
      fun _ hy => mem_filter.mpr ⟨mem_univ _, hsub (mem_filter.mp hy).2⟩
    have hx : Sum.inl x ∈ denseV J := by
      apply mem_union_left
      apply mem_map.mpr
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact h.trans_le (by exact_mod_cast card_le_card hs)
    obtain ⟨y,hy⟩ := card_pos.mp hne
    have hc : (x,y) ∈ C := (mem_filter.mp hy).2
    exact (mem_filter.mp hc).2 _ hx (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  · intro y
    by_contra! h
    have hne : 0 < (TheoremP.Light.nbc C y univ).card := by
      exact_mod_cast (show (0:ℝ) < ((TheoremP.Light.nbc C y univ).card : ℝ) from
        lt_of_le_of_lt (by positivity) h)
    have hs : TheoremP.Light.nbc C y univ ⊆ TheoremP.Light.nbc J y univ :=
      fun _ hx => mem_filter.mpr ⟨mem_univ _, hsub (mem_filter.mp hx).2⟩
    have hy : Sum.inr y ∈ denseV J := by
      apply mem_union_right
      apply mem_map.mpr
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [nbr_tr]
      exact h.trans_le (by exact_mod_cast card_le_card hs)
    obtain ⟨x,hx⟩ := card_pos.mp hne
    have hc : (x,y) ∈ C := (mem_filter.mp hx).2
    exact (mem_filter.mp hc).2 _ hy (mem_filter.mpr ⟨mem_univ _, rfl⟩)

/-- No assumption on the gate or list index. Every original term
supplied to the decoder has the diffuse degree bound. -/
theorem oddFN_diffuseDeg (r : ℕ) (i : ι) (q : ℕ) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    ∀ y ∈ Leaves.oddFN (2^r) (netBaseD G g τ Hb i) q, DiffuseDeg (b := b) y.C := by
  intro Hb y hy
  rcases oddFN_unhit G g τ r i q y hy with h | ⟨j,hj,h⟩
  · rw [h]
    simp [DiffuseDeg, TheoremP.Light.nbr, TheoremP.Light.nbc]
    constructor <;> intro <;> positivity
  · rw [h]
    simp only [CtR, HbR, ite_eq_left hj]
    exact diffuseDeg_of_denseV _

end TheoremP.Mobius.Stage
