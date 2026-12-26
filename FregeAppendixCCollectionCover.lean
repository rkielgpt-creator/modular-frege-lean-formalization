module

public import FregeAppendixCPairProb
public import FregeAppendixCFormula
public import FregeAppendixCBudgets
public import FregeAppendixCCover

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light ModTree
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 700000
variable {M n b w L k p : ℕ}

/-- The exact finite formula collection covers every physical pair. The
later support-family argument does not enter this probabilistic existence step. -/
theorem appendixCollectionCover (a p:ℕ) :
    ∃ r₀:ℕ, ∀ r≥r₀, ∀ M n b:ℕ, ∀ hMp:0<M,
      let t:=6*(r+1)
      let k:=2^20*t
      let w:=t/100
      n≤t^a → 2^269*t^2≤n → 1≤b → b≤n → n≤M →
      (M:ℝ)/n≤(1/2^42:ℝ)*t →
      ∃ L:ℕ,∃ families:Fin (2^(t/20))→Fin L→OriginalTerm M b w,
        ModTree.size (List.ofFn fun j=>appendixTreeList p (families j))≤2^r ∧
        ∀ P:AppendixPair M n b,∃j:Fin (2^(t/20)),
          goodList P.rows (P.partner hMp) P.colsFirst P.colsFinal k (families j) := by
  obtain ⟨T₀,hbudget⟩:=appendixBudgets a
  refine ⟨max T₀ 2000,?_⟩
  intro r hr M n b hMp t k w hna hn hb hb' hnM hlam
  let lam:ℝ:=(M:ℝ)/n
  let Pzero := pZero (2*M+b) (2*M-n) w
  let L:=⌈(2^34:ℝ)*lam/Pzero⌉₊
  let q:=exp (-(2^35:ℝ)*lam-2)/3
  have ht:2000≤t := by dsimp [t]; omega
  have ht₀:T₀≤t := by dsimp [t]; omega
  have hnp:0<n := by
    have hp:0<2^269*t^2:=by positivity
    omega
  have htM : t<M := by
    have h1:t<t^2:=by
      rw [pow_two]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    have h2:t^2≤2^269*t^2:=Nat.le_mul_of_pos_left _ (by positivity)
    exact h1.trans_le (h2.trans (hn.trans hnM))
  let _ : Nonempty (Fin (2*M)) := ⟨⟨0,by omega⟩⟩
  have hlamp:0<lam:=by dsimp [lam]; positivity
  obtain ⟨hp,hp8,hphalf,_,_,_,_,_⟩:=paperTrialBounds M n b t ht hn ⟨hb,hb'⟩ hnM hlam
  have hLhi:(L:ℝ)≤(2^34:ℝ)*lam/Pzero+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤(2^34:ℝ)*lam/Pzero)).le
  have hL:=trialCountUpper t w L lam Pzero ht hlam hlamp hp hp8 hLhi
  obtain ⟨hSize,hCover⟩:=hbudget r M n b L ht₀ hnp hnM hb' hna hlam hL
  let X := Fin L→OriginalTerm M b w
  have hwR:w≤2*M+b := by dsimp[w]; omega
  let _ : Nonempty (OriginalTerm M b w) := appendixTermNonempty M b w hwR
  let _ : Nonempty X := inferInstance
  let good (P:AppendixPair M n b) (u:X):Prop:=goodList P.rows (P.partner hMp) P.colsFirst P.colsFinal k u
  have hgood : ∀ P:AppendixPair M n b,
    q≤(((univ : Finset X).filter (good P)).card:ℝ)/Fintype.card X := by
    intro P
    exact appendixPairGoodProbability M n b t ht hn ⟨hb,hb'⟩ hnM hMp hlam P
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := by
    dsimp [q]
    have hh:exp (-(2^35:ℝ)*lam-2)≤1 := exp_le_one_iff.mpr (by linarith only [hlamp])
    exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤3)).trans (by norm_num)
  obtain ⟨fam,hfam⟩:=finiteCoverProb (2^(t/20)) good q hq hq1 hgood hCover
  refine ⟨L,fam,?_ ,?_⟩
  · rw [appendixTreeCollectionSize]
    exact hSize
  · exact hfam

#print axioms appendixCollectionCover
end TheoremP.Mobius.Stage
