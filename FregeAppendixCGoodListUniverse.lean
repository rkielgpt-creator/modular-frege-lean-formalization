module

public import FregeAppendixCGoodList

@[expose] public section
open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 300000
theorem goodListProbabilityWithUniverse {R C : Type} [Fintype R] [Fintype C] [Nonempty C]
    (M n b t : ℕ) (ht:2000≤t) (hn:2^269*t^2≤n) (hb:1≤b ∧ b≤n)
    (hnM:n≤M) (hlam:(M:ℝ)/n≤(1/2^42:ℝ)*t)
    (hR:Fintype.card R=2*M+b) (hC:Fintype.card C=2*M)
    (F:Finset R) (f:R→C) (hF:F.card=2*M-n)
    (D1 D2 : Finset C) (hD1:D1.card=M) (hD2:D2.card=n) :
    let w:=t/100
    let k:=2^20*t
    let lam:ℝ:=(M:ℝ)/n
    let p:=pZero (2*M+b) (2*M-n) w
    let L:=⌈(2^34:ℝ)*lam/p⌉₊
    ∀ I:Fintype (Fin L→RandomTerm R C w M),
      exp (-(2^35:ℝ)*lam-2)/3 ≤
      (((@univ (Fin L→RandomTerm R C w M) I).filter (goodList F f D1 D2 k)).card:ℝ)/
        @Fintype.card (Fin L→RandomTerm R C w M) I := by
  intro w k lam p L I
  let X:=Fin L→RandomTerm R C w M
  let J:Fintype X:=inferInstance
  have hh := goodListProbability M n b t ht hn hb hnM hlam hR hC F f hF D1 D2 hD1 hD2
  have hEq := probUnivIrrel (goodList F f D1 D2 k : X→Prop) J I
  have hq' : exp (-(2^35:ℝ)*lam-2)/3≤prob (@univ X I) (goodList F f D1 D2 k) := by
    have hq : exp (-(2^35:ℝ)*lam-2)/3≤prob (@univ X J) (goodList F f D1 D2 k) := by
      convert! hh using 1
      all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
    exact hq.trans (le_of_eq hEq)
  simpa only [prob_count,card_univ] using hq'
#print axioms goodListProbabilityWithUniverse
end FregeAppendixC
