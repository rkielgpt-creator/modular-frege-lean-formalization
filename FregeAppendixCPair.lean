module

public import TheoremP.D9Lift
public import TheoremP.D9ClassActual
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Vector.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Classical Finset
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Restriction pairs are recorded by their two disjoint fixed matchings on
the initial board. The free label enumerations are irrelevant for the random
list event and need not be counted as extra restrictions. -/
def AppendixPair (M n b : ℕ) :=
  { P : Finset (E (2*M+b) (2*M)) × Finset (E (2*M+b) (2*M)) //
    P.1.card=M ∧ P.2.card=M-n ∧ Disjoint P.1 P.2 ∧ IsMatching (P.1∪P.2) }

instance appendixPairFinite (M n b : ℕ) : Fintype (AppendixPair M n b) := by
  unfold AppendixPair
  infer_instance

def AppendixPair.fixed {M n b : ℕ} (P:AppendixPair M n b) := P.1.1∪P.1.2
def AppendixPair.rows {M n b : ℕ} (P:AppendixPair M n b) := P.fixed.image Prod.fst
def AppendixPair.colsFirst {M n b : ℕ} (P:AppendixPair M n b) :
    Finset (Fin (2*M)) := univ\P.1.1.image Prod.snd
def AppendixPair.colsFinal {M n b : ℕ} (P:AppendixPair M n b) :
    Finset (Fin (2*M)) := univ\P.fixed.image Prod.snd

theorem appendixImageRowsCard {a c : ℕ} (P : Finset (E a c)) (hP:IsMatching P) :
    (P.image Prod.fst).card=P.card :=
  card_image_of_injOn (fun e he f hf h=>Prod.ext h ((hP e he f hf).1 h))
theorem appendixImageColsCard {a c : ℕ} (P : Finset (E a c)) (hP:IsMatching P) :
    (P.image Prod.snd).card=P.card :=
  card_image_of_injOn (fun e he f hf h=>Prod.ext ((hP e he f hf).2 h) h)

theorem AppendixPair.fixedCard {M n b : ℕ} (P:AppendixPair M n b) (hnM:n≤M) :
    P.fixed.card=2*M-n := by
  unfold AppendixPair.fixed
  rw [card_union_of_disjoint P.2.2.2.1,P.2.1,P.2.2.1]
  omega

theorem AppendixPair.rowsCard {M n b : ℕ} (P:AppendixPair M n b) (hnM:n≤M) :
    P.rows.card=2*M-n := by
  rw [AppendixPair.rows,appendixImageRowsCard P.fixed P.2.2.2.2,P.fixedCard hnM]

theorem AppendixPair.firstColsCard {M n b : ℕ} (P:AppendixPair M n b) :
    P.colsFirst.card=M := by
  rw [AppendixPair.colsFirst,card_sdiff_of_subset (subset_univ _),
    appendixImageColsCard P.1.1 (P.2.2.2.2.mono subset_union_left),P.2.1,card_univ,Fintype.card_fin]
  omega

theorem AppendixPair.finalColsCard {M n b : ℕ} (P:AppendixPair M n b) (hnM:n≤M) :
    P.colsFinal.card=n := by
  rw [AppendixPair.colsFinal,card_sdiff_of_subset (subset_univ _),appendixImageColsCard P.fixed P.2.2.2.2,
    P.fixedCard hnM,card_univ,Fintype.card_fin]
  omega

def AppendixPair.partner {M n b : ℕ} (P:AppendixPair M n b) (hM:0<M)
    (x:Fin (2*M+b)) : Fin (2*M) :=
  if h : x∈P.rows then (mem_image.mp h).choose.2 else ⟨0,by omega⟩

theorem AppendixPair.partnerMem {M n b : ℕ} (P:AppendixPair M n b) (hM:0<M)
    {x:Fin (2*M+b)} (hx:x∈P.rows) : (x,P.partner hM x)∈P.fixed := by
  unfold AppendixPair.partner
  rw [dif_pos hx]
  have he := (mem_image.mp hx).choose_spec
  have hrow : (mem_image.mp hx).choose.1=x := he.2
  have hpair : (mem_image.mp hx).choose = (x,(mem_image.mp hx).choose.2) := Prod.ext hrow rfl
  exact hpair ▸ he.1

theorem AppendixPair.cardBound (M n b : ℕ) (hnM:n≤M) (hb:b≤n) :
    Fintype.card (AppendixPair M n b)≤(6*M^2)^(2*M-n) := by
  let E0 := E (2*M+b) (2*M)
  let v (P:AppendixPair M n b) : List.Vector E0 (2*M-n) :=
    ⟨P.1.1.toList++P.1.2.toList,by rw [List.length_append,Finset.length_toList,Finset.length_toList,P.2.1,P.2.2.1]; omega⟩
  have hInj : Function.Injective v := by
    intro P Q h
    have hl : P.1.1.toList++P.1.2.toList=Q.1.1.toList++Q.1.2.toList := congrArg Subtype.val h
    have h1 : P.1.1.toList=Q.1.1.toList := by
      have ht := congrArg (List.take M) hl
      have hp : P.1.1.toList.length=M := by simp [P.2.1]
      have hq : Q.1.1.toList.length=M := by simp [Q.2.1]
      exact List.append_inj_left hl (hp.trans hq.symm)
    have h2 : P.1.2.toList=Q.1.2.toList := by
      rw [h1] at hl
      exact List.append_cancel_left hl
    apply Subtype.ext
    exact Prod.ext (by simpa using congrArg List.toFinset h1) (by simpa using congrArg List.toFinset h2)
  refine (Fintype.card_le_of_injective v hInj).trans ?_
  rw [card_vector]
  apply Nat.pow_le_pow_left
  change Fintype.card (Fin (2*M+b) × Fin (2*M))≤6*M^2
  simp
  nlinarith

end TheoremP.Mobius.Stage

