module

public import FregeAppendixCConditionedPair
public import FregeAppendixCGoodListFinish
public import FregeAppendixCCondition

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option diagnostics true
/-- Complete one-list success event in an abstract finite trial space. -/
def trialGoodList {X R:Type} {L:ℕ} (V:Finset R) (Zero One Shape:X→Prop)
    (AtRow:R→X→Prop) (k:ℕ) (a:Fin L→X) : Prop :=
  (∀i,¬Zero (a i)) ∧ k≤successCount One a ∧
    ¬trialCollision V AtRow a ∧ ∀i,¬Shape (a i)

/-- Scalar closure of survival and the two bad-event bounds. -/
theorem goodMassArithmetic {A m B C D:ℝ} (hA:0≤A) (hNoZero:A≤m)
    (hBase:(98/100:ℝ)*m≤B) (hKeep:B≤C+D) (hShape:D≤A/100) : A/3≤C := by
  have hprod := mul_le_mul_of_nonneg_left hNoZero (by norm_num : (0:ℝ)≤98/100)
  linarith only [hprod,hBase,hKeep,hShape,hA]

/-- Lift the checked two-event bound back to the unconditioned survivor
mass. The subtype remains local to this theorem, not the later union bound. -/
theorem conditionedTrialMass {X R:Type} [Fintype X] [Fintype R] [Nonempty X]
    (L k:ℕ) (V:Finset R) (hVnon:V.Nonempty) (G One:X→Prop) (AtRow:R→X→Prop)
    (hG:∃x,G x) (m q:ℝ) (hm0:0≤m)
    (hMass:prob (univ:Finset X) G=m)
    (hOne:prob (univ:Finset X) One=q)
    (hAt:∀r∈V,prob (univ:Finset X) (AtRow r)=q/V.card)
    (hOneG:∀x,One x→G x) (hAtG:∀r∈V,∀x,AtRow r x→G x)
    (hCb:((L:ℝ)*(q/m))^2/V.card≤1/100)
    (hKb:exp ((k:ℝ)-(L:ℝ)*(q/m)/2)≤1/100) :
    (98/100:ℝ)*m^L≤prob (univ:Finset (Fin L→X))
      (fun a=>(∀i,G (a i)) ∧ k≤successCount One a ∧ ¬trialCollision V AtRow a) := by
  have hh := conditionedGoodPair L k V hVnon G One AtRow hG m q hMass hOne hAt hOneG hAtG hCb hKb
  exact conditionalGoodMass L G hG (fun a=>k≤successCount One a∧¬trialCollision V AtRow a)
    m (98/100) hMass hm0 hh

/-- General finite probabilistic covering lemma. It removes implementation
complexity from the later actual half-row-set specialization. -/
theorem goodListGeneric {X R:Type} [Fintype X] [Fintype R] [Nonempty X]
    {L k:ℕ} (V:Finset R) (Zero One Shape:X→Prop) (AtRow:R→X→Prop) (p q A:ℝ)
    (hpHalf:p≤1/2) (hA:0≤A) (hVnon:V.Nonempty)
    (hPZero:prob (univ:Finset X) Zero=p)
    (hOne:prob (univ:Finset X) One=q)
    (hAt:∀r∈V,prob (univ:Finset X) (AtRow r)=q/V.card)
    (hOneZero:∀x,One x→¬Zero x) (hAtZero:∀r∈V,∀x,AtRow r x→¬Zero x)
    (hNoZero:A≤(1-p)^L)
    (hCb:((L:ℝ)*(q/(1-p)))^2/V.card≤1/100)
    (hKb:exp ((k:ℝ)-(L:ℝ)*(q/(1-p))/2)≤1/100)
    (hShape:prob (univ:Finset (Fin L→X)) (fun a=>∃i,Shape (a i))≤A/100) :
    A/3≤prob (univ:Finset (Fin L→X)) (trialGoodList V Zero One Shape AtRow k) := by
  let G (x:X):Prop:=¬Zero x
  have hGmass : prob (univ : Finset X) G=1-p := by
    have h:=probabilityComplement Zero
    change prob (univ : Finset X) (Zero)+prob (univ : Finset X) G=1 at h
    rw [hPZero] at h
    linarith only [h]
  have hGpos : 0<prob (univ : Finset X) G := by rw [hGmass]; linarith only [hpHalf]
  have hG : ∃ x:X,G x := by
    rw [prob_count] at hGpos
    have hpos : 0<((univ : Finset X).filter G).card := by
      by_contra! h
      have hz:((univ : Finset X).filter G).card=0:=by omega
      rw [hz,Nat.cast_zero,zero_div] at hGpos
      exact (lt_irrefl _ hGpos)
    obtain ⟨x,hx⟩:=card_pos.mp hpos
    exact ⟨x,(mem_filter.mp hx).2⟩
  let Keep (a:Fin L→X):Prop:=k≤successCount One a ∧ ¬trialCollision V AtRow a
  have hBase := conditionedTrialMass L k V hVnon G One AtRow hG (1-p) q
    (by linarith only [hpHalf]) hGmass hOne hAt hOneZero hAtZero hCb hKb
  let ShapeFail (a:Fin L→X):Prop:=∃i,Shape (a i)
  have hShapeSmall : prob (univ : Finset (Fin L→X)) ShapeFail≤A/100 := hShape
  have hkeep : prob (univ : Finset (Fin L→X)) (fun a=>(∀i,G (a i))∧Keep a) ≤
      prob (univ : Finset (Fin L→X)) (trialGoodList V Zero One Shape AtRow k)+prob (univ : Finset (Fin L→X)) ShapeFail := by
    have hh : prob (univ : Finset (Fin L→X)) (fun a=>(∀i,G (a i))∧Keep a) ≤
        prob (univ : Finset (Fin L→X)) (fun a=>trialGoodList V Zero One Shape AtRow k a∨ShapeFail a) := by
      apply prob_mono
      intro a ha h
      by_cases hs : ShapeFail a
      · exact Or.inr hs
      · exact Or.inl ⟨h.1,h.2.1,h.2.2,fun i hi=>hs ⟨i,hi⟩⟩
    exact hh.trans (prob_or _ _ _)
  exact goodMassArithmetic hA hNoZero hBase hkeep hShapeSmall

#print axioms goodListGeneric
end FregeAppendixC
