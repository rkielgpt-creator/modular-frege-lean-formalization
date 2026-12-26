module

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

def appendixPairOf (ρ : FirstR M b) (τ : SecondR M n b) : AppendixPair M n b :=
  ⟨(ρ.fixed,τ.fixed.map ρ.edge),by
    refine ⟨?_,?_,ρ.disjoint _,ρ.matching τ.valid⟩
    · change ρ.fixed.card=M
      have h := (mem_filter.mp (fixed_layer ρ)).2.2
      omega
    · rw [card_map]
      exact (mem_filter.mp (fixed_layer τ)).2.2⟩

theorem pairOfRows (ρ : FirstR M b) (τ : SecondR M n b) :
    (appendixPairOf ρ τ).rows=appendixFixedRows ρ τ := by
  ext x
  rw [appendixFixedRowIff]
  simp [appendixPairOf,AppendixPair.rows,AppendixPair.fixed,appendixFinalFixed,Restriction.extend]

theorem pairOfFirstColumns (ρ : FirstR M b) (τ : SecondR M n b) :
    (appendixPairOf ρ τ).colsFirst=appendixFirstColumns ρ := by
  ext x
  simp only [AppendixPair.colsFirst,appendixPairOf,appendixFirstColumns,mem_sdiff,mem_univ,true_and,
    mem_image,mem_map]
  constructor
  · intro h
    have hf:Free ρ.fixed (.inr x):=fun e he hAt=>h ⟨e,he,hAt⟩
    obtain ⟨i,hi⟩:=ρ.cols x hf
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    rintro ⟨e,he,hAt⟩
    exact ρ.col_free i e he hAt

theorem pairOfFinalColumns (ρ : FirstR M b) (τ : SecondR M n b) :
    (appendixPairOf ρ τ).colsFinal=appendixFinalColumns ρ τ := by
  ext x
  simp only [AppendixPair.colsFinal,AppendixPair.fixed,appendixPairOf,appendixFinalColumns,
    mem_sdiff,mem_univ,true_and,mem_image,mem_map]
  constructor
  · intro h
    have hf:Free (ρ.extend τ.fixed) (.inr x):=fun e he ha=>h ⟨e,he,ha⟩
    have hf1:Free ρ.fixed (.inr x):=fun e he=>hf e (mem_union_left _ he)
    obtain ⟨u,hu⟩:=ρ.cols x hf1
    have hf2:Free τ.fixed (.inr u):= (Restriction.free_extend ρ τ.fixed (.inr u)).1
      (by simpa [Restriction.vertex,hu] using hf)
    obtain ⟨a,ha⟩:=τ.cols u hf2
    exact ⟨a,by simp [Function.Embedding.trans_apply,ha,hu]⟩
  · rintro ⟨a,rfl⟩
    have hf := (Restriction.free_extend ρ τ.fixed (.inr (τ.col a))).2 (τ.col_free a)
    rintro ⟨e,he,heq⟩
    exact hf e he (by simpa [At,Restriction.vertex,Function.Embedding.trans_apply] using heq)

theorem pairOfPartner (ρ : FirstR M b) (τ : SecondR M n b) (hM:0<M)
    {x:Fin (2*M+b)} (hx:x∈appendixFixedRows ρ τ) :
    (appendixPairOf ρ τ).partner hM x=appendixPartner ρ τ hM x := by
  have hm := (appendixPairOf ρ τ).partnerMem hM (by rwa [pairOfRows])
  exact appendixPartnerEq ρ τ hM hm


end TheoremP.Mobius.Stage
