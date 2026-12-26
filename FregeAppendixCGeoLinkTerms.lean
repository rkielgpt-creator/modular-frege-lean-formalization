module

public import FregeAppendixCGeoLinkPair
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
set_option maxHeartbeats 300000

variable {M n b w L k : ℕ}

def appendixFamily (ρ : FirstR M b) (τ : SecondR M n b)
    (a:Fin L→OriginalTerm M b w) : List (Term (n+b) n) :=
  aliveFamily τ (((List.ofFn a).filter fun T=>decide (Disjoint ρ.fixed (appendixForbidden T))).map
    (appendixFirstTerm ρ))

theorem appendixFamilyMem (ρ : FirstR M b) (τ : SecondR M n b) (a:Fin L→OriginalTerm M b w)
    (J:Term (n+b) n) :
    J∈appendixFamily ρ τ a ↔ ∃ j,appendixSurvives ρ τ (a j) ∧
      J=Term.pull τ (appendixFirstTerm ρ (a j)) := by
  unfold appendixFamily aliveFamily
  constructor
  · intro h
    obtain ⟨K,hK,hEq⟩ := List.mem_map.mp h
    obtain ⟨hK,hAlive⟩ := List.mem_filter.mp hK
    obtain ⟨T,hT,hKT⟩ := List.mem_map.mp hK
    obtain ⟨hT,hDisj⟩ := List.mem_filter.mp hT
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hT
    have hAlive' : Alive τ K := of_decide_eq_true hAlive
    have hDisj' : Disjoint ρ.fixed (appendixForbidden T) := of_decide_eq_true hDisj
    refine ⟨j,⟨?_,?_⟩,?_⟩
    · rwa [hj]
    · rw [hj,hKT]; exact hAlive'
    · rw [hj,hKT,hEq]
  · rintro ⟨j,⟨hDisj,hAlive⟩,hJ⟩
    apply List.mem_map.mpr
    refine ⟨appendixFirstTerm ρ (a j),?_,hJ.symm⟩
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true hAlive⟩
    apply List.mem_map.mpr
    refine ⟨a j,?_,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,decide_eq_true hDisj⟩

theorem appendixTypeOneSurvives (ρ : FirstR M b) (τ : SecondR M n b)
    (T:OriginalTerm M b w) (hM:0<M) (r:Fin (2*M+b))
    (ht:typeOneAt (appendixPairOf ρ τ).rows ((appendixPairOf ρ τ).partner hM) r T) :
    appendixSurvives ρ τ T := by
  rw [appendixSurviveIff ρ τ T hM]
  intro i hi hf
  have hf' : i∈(appendixPairOf ρ τ).rows := by rwa [pairOfRows]
  rw [←pairOfPartner ρ τ hM hf]
  exact ht.2 i (mem_inter.mpr ⟨hi,hf'⟩)

theorem appendixTypeOnePullH (ρ : FirstR M b) (τ : SecondR M n b)
    (T:OriginalTerm M b w) (hM:0<M) (hw:100*w<M) (hsh:appendixShapeFirst ρ T)
    (r:Fin (n+b))
    (ht:typeOneAt (appendixPairOf ρ τ).rows ((appendixPairOf ρ τ).partner hM)
      (ρ.row (τ.row r)) T) :
    (Term.pull τ (appendixFirstTerm ρ T)).H={.inl r} := by
  rw [appendixPullH ρ τ T hM hw hsh]
  ext v
  rw [mem_singleton]
  cases v with
  | inr j =>
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_map.mp h
      cases hi
    · intro h
      cases h
  | inl i =>
    have hfree : ∀ j:Fin (n+b),ρ.row (τ.row j)∉(appendixPairOf ρ τ).rows := by
      intro j
      rw [pairOfRows,appendixFixedRows]
      intro h
      exact (mem_sdiff.mp h).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    constructor
    · intro h
      obtain ⟨j,hj,hji⟩ := mem_map.mp h
      have hji' : j=i := Sum.inl.inj hji
      subst j
      have hi := (mem_filter.mp hj).2
      have hset : ρ.row (τ.row i)∈T.1.1\(appendixPairOf ρ τ).rows := mem_sdiff.mpr ⟨hi,hfree i⟩
      rw [ht.1,mem_singleton] at hset
      exact congrArg Sum.inl (τ.row.injective (ρ.row.injective hset))
    · intro hi
      have he : i=r := Sum.inl.inj hi
      subst i
      have hset : ρ.row (τ.row r)∈T.1.1\(appendixPairOf ρ τ).rows := by rw [ht.1]; simp
      exact mem_map.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hset).1⟩,rfl⟩

theorem appendixAllTerms (ρ : FirstR M b) (τ : SecondR M n b)
    (a:Fin L→OriginalTerm M b w) (hM:0<M) (hw:100*w<M)
    (hno:∀j,¬typeZero (appendixPairOf ρ τ).rows ((appendixPairOf ρ τ).partner hM) (a j))
    (hsh:∀j,appendixShapeFirst ρ (a j)) :
    ∀ J∈appendixFamily ρ τ a,J.H.Nonempty ∧ J.C=∅ := by
  intro J hJ
  obtain ⟨j,hAlive,rfl⟩ := (appendixFamilyMem ρ τ a J).mp hJ
  have hSurv := (appendixSurviveIff ρ τ (a j) hM).mp hAlive
  have hFree : ∃ x∈(a j).1.1, x∉appendixFixedRows ρ τ := by
    by_contra! hnone
    apply hno j
    refine ⟨?_,?_⟩
    · intro i hi
      rw [pairOfRows]
      exact hnone i hi
    · intro i hi
      rw [pairOfPartner ρ τ hM (hnone i hi)]
      exact hSurv i hi (hnone i hi)
  obtain ⟨x,hx,hxfree⟩ := hFree
  have hf : x∈appendixFreeRows ρ τ := by
    by_contra h
    exact hxfree (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  obtain ⟨i,_,hi⟩:=mem_map.mp hf
  change ρ.row (τ.row i)=x at hi
  constructor
  · refine ⟨.inl i,?_⟩
    rw [appendixPullH ρ τ (a j) hM hw (hsh j)]
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hx⟩,rfl⟩
  · have hC:=appendixFirstDiffuseEmpty ρ (a j) hM hw (hsh j)
    change τ.residual (appendixFirstTerm ρ (a j)).C=∅
    rw [hC]
    simp [Restriction.residual]


#print axioms appendixFamilyMem
#print axioms appendixTypeOnePullH
#print axioms appendixAllTerms
end TheoremP.Mobius.Stage
