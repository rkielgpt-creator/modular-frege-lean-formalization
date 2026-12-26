module

public import FregeAppendixCGoodListUniverse
public import FregeAppendixCGeometry
public import FregeAppendixCPair

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 500000

/-- The exact finite term sample space is nonempty. -/
theorem appendixTermNonempty (M b w:ℕ) (hwR:w≤2*M+b) : Nonempty (OriginalTerm M b w) := by
  obtain ⟨A,_,hA⟩:=Finset.exists_subset_card_eq (s:=(univ:Finset (Fin (2*M+b))))
    (by simpa using hwR)
  obtain ⟨B,_,hB⟩:=Finset.exists_subset_card_eq (s:=(univ:Finset (Fin (2*M))))
    (by simp; omega : M≤(univ:Finset (Fin (2*M))).card)
  exact ⟨⟨⟨A,hA⟩,fun _=>⟨B,hB⟩⟩⟩

/-- Uniform good-list probability at an actual physical restriction pair. -/
theorem appendixPairGoodProbability (M n b t:ℕ) (ht:2000≤t) (hn:2^269*t^2≤n)
    (hb:1≤b∧b≤n) (hnM:n≤M) (hM:0<M) (hlam:(M:ℝ)/n≤(1/2^42:ℝ)*t)
    (P:AppendixPair M n b) :
    let w:=t/100
    let k:=2^20*t
    let lam:ℝ:=(M:ℝ)/n
    let p:=pZero (2*M+b) (2*M-n) w
    let L:=⌈(2^34:ℝ)*lam/p⌉₊
    exp (-(2^35:ℝ)*lam-2)/3 ≤
      (((univ:Finset (Fin L→OriginalTerm M b w)).filter
        (goodList P.rows (P.partner hM) P.colsFirst P.colsFinal k)).card:ℝ)/
          Fintype.card (Fin L→OriginalTerm M b w) := by
  intro w k lam p L
  let _ : Nonempty (Fin (2*M)) := ⟨⟨0,by omega⟩⟩
  have hh := goodListProbabilityWithUniverse M n b t ht hn hb hnM hlam
    (Fintype.card_fin (2*M+b)) (Fintype.card_fin (2*M)) P.rows (P.partner hM)
    (P.rowsCard hnM) P.colsFirst P.colsFinal P.firstColsCard (P.finalColsCard hnM)
    (inferInstance : Fintype (Fin L→OriginalTerm M b w))
  have hR : (fun x y:Fin (2*M+b)=>Classical.propDecidable (x=y)) =
      (inferInstance:DecidableEq (Fin (2*M+b))) := Subsingleton.elim _ _
  have hC : (fun x y:Fin (2*M)=>Classical.propDecidable (x=y)) =
      (inferInstance:DecidableEq (Fin (2*M))) := Subsingleton.elim _ _
  rw [hR,hC] at hh
  exact hh

#print axioms appendixPairGoodProbability
end TheoremP.Mobius.Stage
