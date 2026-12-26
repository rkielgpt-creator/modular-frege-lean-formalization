module

public import TheoremP.D9Orig
public import TheoremP.D9Lift
public import TheoremP.D9ClassQuery
public import TheoremP.D9SatSweep
public import FregeAppendixCTermCounts
public import FregeAppendixCSupportCount

@[expose] public section

open Classical Finset
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

variable {M n b w : ℕ}
abbrev OriginalTerm (M b w : ℕ) := RandomTerm (Fin (2*M+b)) (Fin (2*M)) w M
abbrev FirstR (M b : ℕ) := Restriction (2*M+b) (2*M) (M+b) M
abbrev SecondR (M n b : ℕ) := Restriction (M+b) M (n+b) n

def appendixForbidden (T : OriginalTerm M b w) : Finset (E (2*M+b) (2*M)) :=
  univ.filter fun e=>e.1∈T.1.1 ∧ ¬ contains e.2 (T.2 e.1)

def appendixFirstColumns (ρ : FirstR M b) : Finset (Fin (2*M)) := univ.map ρ.col
def appendixFinalColumns (ρ : FirstR M b) (τ : SecondR M n b) : Finset (Fin (2*M)) :=
  univ.map (τ.col.trans ρ.col)

def appendixFreeRows (ρ : FirstR M b) (τ : SecondR M n b) : Finset (Fin (2*M+b)) :=
  univ.map (τ.row.trans ρ.row)

def appendixFixedRows (ρ : FirstR M b) (τ : SecondR M n b) : Finset (Fin (2*M+b)) :=
  univ \ appendixFreeRows ρ τ

def appendixFinalFixed (ρ : FirstR M b) (τ : SecondR M n b) :
    Finset (E (2*M+b) (2*M)) := ρ.extend τ.fixed

theorem appendixFixedMatching (ρ : FirstR M b) (τ : SecondR M n b) :
    IsMatching (appendixFinalFixed ρ τ) := ρ.matching τ.valid

theorem appendixFreeRowsCard (ρ : FirstR M b) (τ : SecondR M n b) :
    (appendixFreeRows ρ τ).card=n+b := by simp [appendixFreeRows]

theorem appendixFixedRowsCard (ρ : FirstR M b) (τ : SecondR M n b) (hnM : n≤M) :
    (appendixFixedRows ρ τ).card=2*M-n := by
  rw [appendixFixedRows,card_sdiff_of_subset (subset_univ _),appendixFreeRowsCard,card_univ,Fintype.card_fin]
  omega

theorem appendixFixedRowIff (ρ : FirstR M b) (τ : SecondR M n b) (x : Fin (2*M+b)) :
    x∈appendixFixedRows ρ τ ↔ ∃ e∈appendixFinalFixed ρ τ,e.1=x := by
  constructor
  · intro h
    by_contra! hn
    have hfree : Free (appendixFinalFixed ρ τ) (.inl x) := fun e he=>hn e he
    have hfree1 : Free ρ.fixed (.inl x) := fun e he=>hfree e (mem_union_left _ he)
    obtain ⟨u,hu⟩ := ρ.rows x hfree1
    have hfree2 : Free τ.fixed (.inl u) := by
      apply (Restriction.free_extend ρ τ.fixed (.inl u)).1
      simpa [appendixFinalFixed,Restriction.vertex,hu] using hfree
    obtain ⟨i,hi⟩ := τ.rows u hfree2
    exact (mem_sdiff.mp h).2 (mem_map.mpr ⟨i,mem_univ _,by simpa [Function.Embedding.trans_apply,hi,hu]⟩)
  · rintro ⟨e,he,hrow⟩
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    have hfree2 := τ.row_free i
    have hfree := (Restriction.free_extend ρ τ.fixed (.inl (τ.row i))).2 hfree2
    exact hfree e he (by change e.1=ρ.row (τ.row i); exact hrow.trans hi.symm)

/-- A fixed-row partner selector, irrelevant on final free rows. -/
def appendixPartner (ρ : FirstR M b) (τ : SecondR M n b) (hM:0<M)
    (x : Fin (2*M+b)) : Fin (2*M) :=
  if h : x∈appendixFixedRows ρ τ then ((appendixFixedRowIff ρ τ x).1 h).choose.2
  else ⟨0,by omega⟩

theorem appendixPartnerMem (ρ : FirstR M b) (τ : SecondR M n b) (hM:0<M)
    {x : Fin (2*M+b)} (hx:x∈appendixFixedRows ρ τ) :
    (x,appendixPartner ρ τ hM x)∈appendixFinalFixed ρ τ := by
  unfold appendixPartner
  rw [dif_pos hx]
  have he := ((appendixFixedRowIff ρ τ x).1 hx).choose_spec
  have hpair : ((appendixFixedRowIff ρ τ x).1 hx).choose = (x,((appendixFixedRowIff ρ τ x).1 hx).choose.2) := Prod.ext he.2 rfl
  exact hpair ▸ he.1

theorem appendixPartnerEq (ρ : FirstR M b) (τ : SecondR M n b) (hM:0<M)
    {e : E (2*M+b) (2*M)} (he:e∈appendixFinalFixed ρ τ) :
    e.2=appendixPartner ρ τ hM e.1 := by
  have hx := (appendixFixedRowIff ρ τ e.1).2 ⟨e,he,rfl⟩
  exact (appendixFixedMatching ρ τ _ he _ (appendixPartnerMem ρ τ hM hx)).1 rfl

def appendixFirstTerm (ρ : FirstR M b) (T : OriginalTerm M b w) : Term (M+b) M :=
  Leaves.termOf (ρ.residual (appendixForbidden T)) (denseV (ρ.residual (appendixForbidden T)))

def appendixShapeFirst (ρ : FirstR M b) (T : OriginalTerm M b w) : Prop :=
  ∀ i∈T.1.1, M≤4*(appendixFirstColumns ρ \ (T.2 i).1).card
def appendixShapeFinal (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w) : Prop :=
  ∀ i∈T.1.1, 2*n≤5*(appendixFinalColumns ρ τ ∩ (T.2 i).1).card

theorem appendixNbrCount (ρ : FirstR M b) (T : OriginalTerm M b w)
    (i : Fin (M+b)) (hi : ρ.row i∈T.1.1) :
    (TheoremP.Light.nbr (ρ.residual (appendixForbidden T)) i univ).card =
      (appendixFirstColumns ρ \ (T.2 (ρ.row i)).1).card := by
  have hm : (TheoremP.Light.nbr (ρ.residual (appendixForbidden T)) i univ).map ρ.col =
      appendixFirstColumns ρ \ (T.2 (ρ.row i)).1 := by
    ext y
    simp only [TheoremP.Light.nbr,appendixFirstColumns,mem_map,mem_filter,mem_univ,true_and,mem_sdiff,
      Restriction.residual,mem_preimage,appendixForbidden,Restriction.edge,hi]
    aesop
  rw [←hm,card_map]

theorem appendixDenseRows (ρ : FirstR M b) (T : OriginalTerm M b w)
    (hM:0<M) (hw : 100*w<M) (hshape:appendixShapeFirst ρ T) :
    (appendixFirstTerm ρ T).H =
      ((univ : Finset (Fin (M+b))).filter fun i=>ρ.row i∈T.1.1).map
        ⟨Sum.inl,Sum.inl_injective⟩ := by
  have hcol (a:Fin M) : (TheoremP.Light.nbc (ρ.residual (appendixForbidden T)) a univ).card≤w := by
    have hsub : (TheoremP.Light.nbc (ρ.residual (appendixForbidden T)) a univ).map ρ.row⊆T.1.1 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
      have hEdge : ρ.edge (i,a)∈appendixForbidden T := by
        simpa [Restriction.residual] using ((mem_filter.mp hi).2)
      exact (mem_filter.mp hEdge).2.1
    have := card_le_card hsub
    rw [card_map,T.1.2] at this
    exact this
  have hrow (i:Fin (M+b)) :
      ((M:ℝ)/100 < ((TheoremP.Light.nbr (ρ.residual (appendixForbidden T)) i univ).card:ℝ))
        ↔ ρ.row i∈T.1.1 := by
    constructor
    · intro h
      by_contra hn
      have h0 : TheoremP.Light.nbr (ρ.residual (appendixForbidden T)) i univ=∅ := by
        ext a
        simp [TheoremP.Light.nbr,Restriction.residual,appendixForbidden,Restriction.edge,hn]
      rw [h0] at h
      simp at h
      have hMr : 0<(M:ℝ) := by exact_mod_cast hM
      linarith
    · intro h
      rw [appendixNbrCount ρ T i h]
      have hh := hshape (ρ.row i) h
      have hMr : 0<(M:ℝ) := by exact_mod_cast hM
      have hR : (M:ℝ)≤4*((appendixFirstColumns ρ \ (T.2 (ρ.row i)).1).card:ℝ) := by exact_mod_cast hh
      linarith
  ext v
  cases v with
  | inl i =>
    simpa [appendixFirstTerm,Leaves.termOf,denseV,TheoremP.Light.Classes.heavy] using hrow i
  | inr a =>
    have hrc : ((TheoremP.Light.nbc (ρ.residual (appendixForbidden T)) a univ).card:ℝ)≤(M:ℝ)/100 := by
      have hc : ((TheoremP.Light.nbc (ρ.residual (appendixForbidden T)) a univ).card:ℝ)≤(w:ℝ) := by exact_mod_cast hcol a
      have hwr : 100*(w:ℝ)<(M:ℝ) := by exact_mod_cast hw
      linarith
    simp [appendixFirstTerm,Leaves.termOf,denseV,TheoremP.Light.Classes.heavyCol,TheoremP.Light.Classes.heavy,TheoremP.Light.Classes.nbr_tr,not_lt_of_ge hrc]

theorem appendixFirstDiffuseEmpty (ρ : FirstR M b) (T : OriginalTerm M b w)
    (hM:0<M) (hw : 100*w<M) (hshape:appendixShapeFirst ρ T) :
    (appendixFirstTerm ρ T).C=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hJ : e∈ρ.residual (appendixForbidden T) := (mem_filter.mp he).1
  have hi : ρ.row e.1∈T.1.1 := by
    simpa [Restriction.residual,appendixForbidden,Restriction.edge] using
      ((mem_filter.mp (show ρ.edge e∈appendixForbidden T by simpa [Restriction.residual] using hJ)).2.1)
  have hH : Sum.inl e.1∈(appendixFirstTerm ρ T).H := by
    rw [appendixDenseRows ρ T hM hw hshape]
    exact mem_map.mpr ⟨e.1,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  exact (mem_filter.mp he).2 _ hH (by simp [edgesAt,At])

def appendixSurvives (ρ : FirstR M b) (τ : SecondR M n b)
    (T : OriginalTerm M b w) : Prop :=
  Disjoint ρ.fixed (appendixForbidden T) ∧ Alive τ (appendixFirstTerm ρ T)

theorem appendixSurviveIff (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w) (hM:0<M) :
    appendixSurvives ρ τ T ↔
      ∀ i∈T.1.1, i∈appendixFixedRows ρ τ → contains (appendixPartner ρ τ hM i) (T.2 i) := by
  unfold appendixSurvives appendixFirstTerm
  rw [alive_termOf_iff,← ρ.avoid τ.fixed (appendixForbidden T)]
  rw [disjoint_left]
  constructor
  · intro h i hi hf
    have he := appendixPartnerMem ρ τ hM hf
    by_contra hn
    exact h he (mem_filter.mpr ⟨mem_univ _,hi,hn⟩)
  · intro h e he hbad
    obtain ⟨_,hi,hnot⟩ := mem_filter.mp hbad
    have hf := (appendixFixedRowIff ρ τ e.1).2 ⟨e,he,rfl⟩
    exact hnot (by simpa [appendixPartnerEq ρ τ hM he] using h e.1 hi hf)

theorem appendixPullH (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w)
    (hM:0<M) (hw : 100*w<M) (hsh:appendixShapeFirst ρ T) :
    (Term.pull τ (appendixFirstTerm ρ T)).H =
      ((univ : Finset (Fin (n+b))).filter fun i=>ρ.row (τ.row i)∈T.1.1).map
        ⟨Sum.inl,Sum.inl_injective⟩ := by
  ext v
  rw [mem_pullH,appendixDenseRows ρ T hM hw hsh]
  cases v <;> simp [Restriction.vertex]

theorem appendixPullAllowed (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w)
    (i : Fin (n+b)) (a:Fin n)
    (ha : contains (ρ.col (τ.col a)) (T.2 (ρ.row (τ.row i)))) :
    (i,a)∈(Term.pull τ (appendixFirstTerm ρ T)).A (.inl i) := by
  rw [mem_pullA]
  change τ.edge (i,a)∈edgesAt (τ.vertex (.inl i))\ρ.residual (appendixForbidden T)
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro h
    have hbad : ρ.edge (τ.edge (i,a))∈appendixForbidden T := by
      simpa [Restriction.residual] using h
    have hnot := (mem_filter.mp hbad).2.2
    exact hnot (by simpa [Restriction.edge] using ha)

def appendixAllowedFinal (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w)
    (i:Fin (n+b)) : Finset (Fin n) :=
  univ.filter fun a=>contains (ρ.col (τ.col a)) (T.2 (ρ.row (τ.row i)))

theorem appendixAllowedFinalCard (ρ : FirstR M b) (τ : SecondR M n b) (T : OriginalTerm M b w)
    (i:Fin (n+b)) :
    (appendixAllowedFinal ρ τ T i).card =
      (appendixFinalColumns ρ τ ∩ (T.2 (ρ.row (τ.row i))).1).card := by
  have hmap : (appendixAllowedFinal ρ τ T i).map (τ.col.trans ρ.col) =
      appendixFinalColumns ρ τ ∩ (T.2 (ρ.row (τ.row i))).1 := by
    ext a
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,(mem_filter.mp hj).2⟩
    · intro h
      obtain ⟨hj,hA⟩ := mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hA⟩,rfl⟩
  rw [←hmap,card_map]

end TheoremP.Mobius.Stage

