module

public import FregeAppendixCGeoLinkTerms
public import FregeAppendixCGoodListDefs
public import FregeAppendixCBudgets
public import FregeAppendixCGeometry
public import FregeAppendixCCondition

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 500000

variable {M n b w L k : ℕ}

/-- Type-one terms supply k distinct final free rows; their allowed
sets retain at least two fifths of the final columns. -/
theorem appendixSelectedRows (ρ : FirstR M b) (τ : SecondR M n b)
    (a:Fin L→OriginalTerm M b w) (hM:0<M) (hnM:n≤M) (hw:100*w<M)
    (hgood:goodList (appendixPairOf ρ τ).rows ((appendixPairOf ρ τ).partner hM)
      (appendixPairOf ρ τ).colsFirst (appendixPairOf ρ τ).colsFinal k a) :
    ∃ (row:Fin k↪Fin (n+b)) (A:Fin k→Finset (Fin n)),
      (∀ i,2*n≤5*(A i).card) ∧
      ∀ i,∃ J∈appendixFamily ρ τ a,J.H={.inl (row i)} ∧
        ∀ c∈A i,(row i,c)∈J.A (.inl (row i)) := by
  let P := appendixPairOf ρ τ
  let I := (univ : Finset (Fin L)).filter fun j=>typeOne P.rows (P.partner hM) (a j)
  have hI:k≤I.card := hgood.2.1
  obtain ⟨e : Fin k↪↥I⟩ : Nonempty (Fin k↪↥I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hI)
  have hOne (j:↥I) : typeOne P.rows (P.partner hM) (a j.1) := (mem_filter.mp j.2).2
  let freeRow (j:↥I) := (hOne j).choose
  have hfree j:= (hOne j).choose_spec.1
  have hType j:= (hOne j).choose_spec.2
  have hfree' (j:↥I):freeRow j∈appendixFreeRows ρ τ := by
    by_contra hh
    have hh' : freeRow j∈appendixFixedRows ρ τ := mem_sdiff.mpr ⟨mem_univ _,hh⟩
    rw [←pairOfRows ρ τ] at hh'
    exact hfree j hh' 
  let localRow (j:↥I) : Fin (n+b) := (mem_map.mp (hfree' j)).choose
  have hlr (j:↥I) : ρ.row (τ.row (localRow j))=freeRow j :=
    (mem_map.mp (hfree' j)).choose_spec.2
  have hInj : Function.Injective localRow := by
    intro i j h
    by_contra hn
    have he : freeRow i=freeRow j := (hlr i).symm.trans (by rw [h,hlr])
    have hne : (i.1:Fin L)≠j.1 := fun h=>hn (Subtype.ext h)
    apply hgood.2.2.1
    exact ⟨i.1,j.1,hne,freeRow i,hfree i,hType i,by simpa [he] using hType j⟩
  let row : Fin k↪Fin (n+b) := e.trans ⟨localRow,hInj⟩
  let A (i:Fin k) := appendixAllowedFinal ρ τ (a (e i).1) (row i)
  refine ⟨row,A,?_,?_⟩
  · intro i
    have hgood' := hgood.2.2.2 (e i).1
    have hmem : freeRow (e i)∈(a (e i).1).1.1 := by
      have hset := (hType (e i)).1
      have hh : freeRow (e i)∈(a (e i).1).1.1\P.rows := by rw [hset]; simp [freeRow]
      exact (mem_sdiff.mp hh).1
    have hh := (not_exists.mp hgood') (freeRow (e i))
    have hN : 2*n≤5*((appendixFinalColumns ρ τ)∩((a (e i).1).2 (freeRow (e i))).1).card := by
      have h2 := (not_or.mp (not_and.mp hh hmem)).2
      rw [((appendixPairOf ρ τ).finalColsCard hnM),pairOfFinalColumns] at h2
      exact Nat.le_of_not_gt h2
    change 2*n≤5*(appendixAllowedFinal ρ τ (a (e i).1) (localRow (e i))).card
    rw [appendixAllowedFinalCard,hlr]
    exact hN
  · intro i
    let T:=a (e i).1
    have htype := hType (e i)
    have hsurv:=appendixTypeOneSurvives ρ τ T hM (freeRow (e i)) htype
    let J:=Term.pull τ (appendixFirstTerm ρ T)
    have hJ:J∈appendixFamily ρ τ a := (appendixFamilyMem ρ τ a J).mpr ⟨(e i).1,hsurv,rfl⟩
    have hshape : appendixShapeFirst ρ T := by
      intro j hj
      have hh := (not_exists.mp (hgood.2.2.2 (e i).1)) j
      have h1 := (not_or.mp (not_and.mp hh hj)).1
      apply Nat.le_of_not_gt
      simpa only [P,pairOfFirstColumns] using h1
    refine ⟨J,hJ,?_,?_⟩
    · apply appendixTypeOnePullH ρ τ T hM hw hshape
      change typeOneAt P.rows (P.partner hM) (ρ.row (τ.row (localRow (e i)))) T
      rw [hlr]
      exact htype
    · intro c hc
      apply appendixPullAllowed ρ τ T
      exact (mem_filter.mp hc).2

#print axioms appendixSelectedRows
end TheoremP.Mobius.Stage

