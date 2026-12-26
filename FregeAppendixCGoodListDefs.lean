module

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

def collision {R C : Type} [DecidableEq R] {w M L : ℕ}
    (F:Finset R) (f:R→C) (a:Fin L→RandomTerm R C w M) : Prop :=
  ∃ i j, i≠j ∧ ∃ r∉F, typeOneAt F f r (a i) ∧ typeOneAt F f r (a j)

def goodList {R C : Type} [DecidableEq R] [DecidableEq C] {w M L : ℕ}
    (F:Finset R) (f:R→C) (D1 D2:Finset C) (k:ℕ)
    (a:Fin L→RandomTerm R C w M) : Prop :=
  (∀i,¬typeZero F f (a i)) ∧ k≤successCount (typeOne F f) a ∧
  ¬collision F f a ∧ ∀i,¬shapeBad D1 D2 (a i)

end FregeAppendixC
