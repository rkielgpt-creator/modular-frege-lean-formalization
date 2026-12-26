module

public import FregeAppendixCGoodListGeneric
public import FregeAppendixCGoodListDefs
public import FregeAppendixCGoodListFinish
public import FregeAppendixCListShapeBudget
public import FregeAppendixCTermProb
public import FregeAppendixCShapeProb
public import FregeAppendixCCondition
public import FregeAppendixCConstants

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

/-- Finite conditioned-product argument, with measured one-trial events and
all actual numerical budgets passed explicitly to avoid large definitional reductions. -/
theorem goodListFromTrials {R C:Type} [Fintype R] [Fintype C] {w M L k:ℕ}
    [Nonempty (RandomTerm R C w M)]
    (F:Finset R) (f:R→C) (D1 D2:Finset C) (p q A:ℝ)
    (hpHalf:p≤1/2) (hA:0≤A) (hVnon:(Fᶜ:Finset R).Nonempty)
    (hPZero:prob (univ:Finset (RandomTerm R C w M)) (typeZero F f)=p)
    (hOne:prob (univ:Finset (RandomTerm R C w M)) (typeOne F f)=q)
    (hAt:∀r∉F,prob (univ:Finset (RandomTerm R C w M)) (typeOneAt F f r)=q/(Fᶜ:Finset R).card)
    (hNoZero:A≤(1-p)^L)
    (hCb:((L:ℝ)*(q/(1-p)))^2/(Fᶜ:Finset R).card≤1/100)
    (hKb:exp ((k:ℝ)-(L:ℝ)*(q/(1-p))/2)≤1/100)
    (hShape:prob (univ:Finset (Fin L→RandomTerm R C w M))
      (fun a=>∃i,shapeBad D1 D2 (a i))≤A/100) :
    A/3≤prob (univ:Finset (Fin L→RandomTerm R C w M)) (goodList F f D1 D2 k) := by
  have hh := goodListGeneric (L:=L) (k:=k) (Fᶜ:Finset R) (typeZero F f) (typeOne F f)
    (shapeBad D1 D2) (typeOneAt F f) p q A hpHalf hA hVnon hPZero hOne
    (fun r hr=>hAt r (mem_compl.mp hr))
    (fun x h h0=>typeZeroNoOne h0 h)
    (fun r hr x h h0=>typeZeroNoOne h0 ⟨r,mem_compl.mp hr,h⟩)
    hNoZero hCb hKb hShape
  refine hh.trans (le_of_eq ?_)
  apply probUnivCongr
  intro a
  simp only [trialGoodList,goodList,trialCollision,collision,mem_compl]

#print axioms goodListFromTrials
end FregeAppendixC
