module

public import FregeAppendixCCondition

@[expose] public section
open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 200000
/-- Lower bound for a conditional product event, with its nonnegative
one-trial mass explicit. -/
theorem conditionalGoodMass {X:Type} [Fintype X] [Nonempty X]
    (L:ℕ) (G:X→Prop) (hG:∃x,G x) (P:(Fin L→X)→Prop) (m a:ℝ)
    (hm:prob (univ:Finset X) G=m) (hm0:0≤m)
    (ha:a≤prob (univ:Finset (Fin L→{x:X//G x})) (fun f=>P (fun i=>(f i).1))) :
    a*m^L≤prob (univ:Finset (Fin L→X)) (fun f=>(∀i,G (f i))∧P f) := by
  rw [conditionalProduct L G hG P,hm,mul_comm a]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hm0 L)
#print axioms conditionalGoodMass
end FregeAppendixC
