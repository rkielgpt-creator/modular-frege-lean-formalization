module

public import FregeAppendixCGoodListFinish
public import FregeAppendixCCondition

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 300000
/-- Collision between distinct trials at a common designated label. -/
def trialCollision {X R:Type} {L:ℕ} (V:Finset R) (AtRow:R→X→Prop) (a:Fin L→X) : Prop :=
  ∃ i j, i≠j ∧ ∃r∈V,AtRow r (a i) ∧ AtRow r (a j)

/-- The conditioned independent trials retain at least 98 percent mass once
both the too-small count and marked-row collision bounds are supplied. -/
theorem conditionedGoodPair {X R:Type} [Fintype X] [Fintype R] [Nonempty X]
    (L k:ℕ) (V:Finset R) (hVnon:V.Nonempty) (G One:X→Prop) (AtRow:R→X→Prop)
    (hG:∃x,G x) (m q:ℝ)
    (hMass:prob (univ:Finset X) G=m)
    (hOne:prob (univ:Finset X) One=q)
    (hAt:∀r∈V,prob (univ:Finset X) (AtRow r)=q/V.card)
    (hOneG:∀x,One x→G x) (hAtG:∀r∈V,∀x,AtRow r x→G x)
    (hCb:((L:ℝ)*(q/m))^2/V.card≤1/100)
    (hKb:exp ((k:ℝ)-(L:ℝ)*(q/m)/2)≤1/100) :
    (98/100:ℝ)≤prob (univ:Finset (Fin L→{x:X//G x}))
       (fun a=>k≤successCount One (fun i=>(a i).1) ∧
          ¬trialCollision V AtRow (fun i=>(a i).1)) := by
  let X₀ : Type := {x:X//G x}
  let _ : Nonempty X₀ := ⟨⟨hG.choose,hG.choose_spec⟩⟩
  let q₀ := q/m
  let P (x:X₀):Prop:=One x.1
  have hOne0 : prob (univ : Finset X₀) P=q₀ := by
    have hh := subtypeProbability G (One) hG
    have hE : (fun x:X=>G x∧One x)=One := by
      funext x
      apply propext
      exact ⟨fun h=>h.2,fun h=>⟨hOneG x h,h⟩⟩
    rw [hE,hOne,hMass] at hh
    convert! hh using 1
    all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
  let Evt (r:R) (x:X₀):Prop:=AtRow r x.1
  have hEvt : ∀ r∈V,prob (univ:Finset X₀) (Evt r)=q₀/V.card := by
    intro r hr
    have hsub := subtypeProbability G (AtRow r) hG
    have hE : (fun x:X=>G x∧AtRow r x)=AtRow r := by
      funext x
      apply propext
      exact ⟨fun h=>h.2,fun h=>⟨hAtG r hr x h,h⟩⟩
    rw [hE,hMass,hAt r hr] at hsub
    calc
      _ = (q/(V.card:ℝ))/m := by
        convert! hsub using 1
        all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
      _ = _ := by dsimp [q₀]; ring
  have hColl := uniformCollisionBound L V hVnon Evt q₀ hEvt
  let Q (a:Fin L→X₀):Prop:=trialCollision V AtRow (fun i=>(a i).1)
  have hColl' : prob (univ : Finset (Fin L→X₀)) Q ≤ ((L:ℝ)*q₀)^2/V.card := by
    simpa only [Q,trialCollision,Evt] using hColl
  have hCollSmall : prob (univ:Finset (Fin L→X₀)) Q≤1/100 := hColl'.trans hCb
  let BadCount (a:Fin L→X₀):Prop:=successCount P a<k
  have hcount := independentLowerTail L k P
  have hCount0 : prob (univ : Finset (Fin L→X₀)) BadCount≤
      exp ((k:ℝ)-(L:ℝ)*q₀/2) := by
    have hqeq : (((univ : Finset X₀).filter P).card:ℝ)/(Fintype.card X₀:ℝ)=q₀ := by
      simpa [prob_count] using hOne0
    have hh : (L:ℝ)*(((univ : Finset X₀).filter P).card:ℝ)/(2*Fintype.card X₀) =
        (L:ℝ)*q₀/2 := by rw [←hqeq]; ring
    rwa [hh] at hcount
  have hCountSmall : prob (univ : Finset (Fin L→X₀)) BadCount≤1/100 := hCount0.trans hKb
  have hBoth := twoGoodEvents BadCount Q hCountSmall hCollSmall
  let Keep (a:Fin L→X):Prop:=k≤successCount (One) a ∧ ¬trialCollision V AtRow a
  have hBoth' : (98/100:ℝ)≤prob (univ : Finset (Fin L→X₀))
      (fun a=>Keep (fun i=>(a i).1)) := by
    convert! hBoth using 1
    apply probUnivCongr
    intro a
    simp only [Keep,BadCount,Q,not_lt] <;> rfl
  convert! hBoth' using 1
  all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _

#print axioms conditionedGoodPair
end FregeAppendixC
