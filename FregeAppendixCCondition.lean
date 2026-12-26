module

public import FregeAppendixCProbTools
public import FregeAppendixCCover
public import FregeAppendixCBinomial
public import TheoremP.LightProb
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem probUnivIrrel {X:Type} (P:X→Prop) (I J:Fintype X) :
    prob (@univ X I) P = prob (@univ X J) P := by
  have h : @univ X I = @univ X J := by ext x; simp
  rw [h]

theorem probUnivCongr {X:Type} (P Q:X→Prop) (h:∀x,P x↔Q x) (I J:Fintype X) :
    prob (@univ X I) P = prob (@univ X J) Q := by
  have he : P=Q := funext (fun x=>propext (h x))
  rw [he]
  exact probUnivIrrel Q I J

theorem equivProbability {X Y : Type} [Fintype X] [Fintype Y] (e : X≃Y) (P : Y→Prop) :
    prob (univ : Finset X) (fun x=>P (e x)) = prob (univ : Finset Y) P := by
  let A := (univ : Finset X).filter fun x=>P (e x)
  let B := (univ : Finset Y).filter P
  let ee : ↥A≃↥B :=
    {toFun:=fun x=>⟨e x.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.2).2⟩⟩
     invFun:=fun y=>⟨e.symm y.1,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp y.2).2⟩⟩
     left_inv:=by intro x; apply Subtype.ext; simp
     right_inv:=by intro y; apply Subtype.ext; simp}
  have h := Fintype.card_congr ee
  rw [prob_count,prob_count,card_univ,card_univ,Fintype.card_congr e]
  change (A.card:ℝ)/Fintype.card Y=(B.card:ℝ)/Fintype.card Y
  have hcard : A.card=B.card := by simpa using h
  rw [hcard]

/-- All trials in the permitted subtype: the conditional joint measure
factorizes into the exact surviving mass times the independent subtype
product-space probability. -/
theorem conditionalProduct {X : Type} [Fintype X] [Nonempty X] (L : ℕ)
    (G : X→Prop) (hG : ∃ x,G x) (P : (Fin L→X)→Prop) :
    prob (univ : Finset (Fin L→X)) (fun f=>(∀ i,G (f i))∧P f) =
      (prob (univ : Finset X) G)^L *
      prob (univ : Finset (Fin L→{x:X//G x})) (fun f=>P (fun i=>(f i).1)) := by
  let GAll (f:Fin L→X) : Prop := ∀ i,G (f i)
  have hgAll : ∃ f,GAll f := by obtain ⟨x,hx⟩:=hG; exact ⟨fun _=>x,fun _=>hx⟩
  let e : {f : Fin L→X//GAll f} ≃ (Fin L→{x:X//G x}) :=
    {toFun:=fun f i=>⟨f.1 i,f.2 i⟩
     invFun:=fun f=>⟨fun i=>(f i).1,fun i=>(f i).2⟩
     left_inv:=by intro f; apply Subtype.ext; funext i; rfl
     right_inv:=by intro f; funext i; apply Subtype.ext; rfl}
  have he := equivProbability e (fun f=>P (fun i=>(f i).1))
  have hcond := subtypeProbability GAll P hgAll
  have hmass : prob (univ : Finset (Fin L→X)) GAll =
      (prob (univ : Finset X) G)^L := by
    rw [prob_count,prob_count,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have hh := avoidCount L (fun x=>¬G x)
    simp only [not_not] at hh
    change ((univ : Finset (Fin L→X)).filter GAll).card = _ at hh
    rw [hh,Nat.cast_pow,div_pow,card_univ]
  have hmasspos : 0<prob (univ : Finset (Fin L→X)) GAll := by
    rw [prob_count]
    apply div_pos
    · exact_mod_cast (card_pos.mpr (by obtain ⟨f,hf⟩:=hgAll; exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩))
    · have : Nonempty (Fin L→X) := inferInstance
      exact_mod_cast (by rw [card_univ]; exact Fintype.card_pos)
  change prob (univ : Finset {f : Fin L→X//GAll f}) (fun f=>P f.1) = _ at he
  have he' : prob (univ : Finset (Fin L→X)) (fun f=>GAll f∧P f) /
      prob (univ : Finset (Fin L→X)) GAll =
      prob (univ : Finset (Fin L→{x:X//G x})) (fun f=>P (fun i=>(f i).1)) := by
    calc
      _ = prob (univ : Finset {f : Fin L→X//GAll f}) (fun f=>P f.1) := by
        convert! hcond.symm using 1
        all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
      _ = _ := by
        convert! he using 1
        all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
  change prob (univ : Finset (Fin L→X)) (fun f=>GAll f∧P f) = _
  rw [←hmass,←he']
  field_simp

/-- Union bound for a collision among distinct independent trial coordinates,
where each of U possible labels has the same success-event probability q/U. -/
theorem uniformCollisionBound {X R : Type} [Fintype X] [Nonempty X] [Fintype R]
    (L : ℕ) (U : Finset R) (hU : U.Nonempty) (Evt : R→X→Prop) (q : ℝ)
    (hprob : ∀ r∈U, prob (univ : Finset X) (Evt r)=q/U.card) :
    prob (univ : Finset (Fin L→X))
      (fun f=>∃ i j : Fin L, i≠j ∧ ∃ r∈U,Evt r (f i)∧Evt r (f j)) ≤
      ((L:ℝ)*q)^2/U.card := by
  have hUc : 0<(U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  let P (ij : Fin L×Fin L) (f : Fin L→X) :=
    ij.1≠ij.2 ∧ ∃ r∈U,Evt r (f ij.1)∧Evt r (f ij.2)
  have hP : ∀ ij : Fin L×Fin L,
      prob (univ : Finset (Fin L→X)) (P ij) ≤ (q^2)/U.card := by
    intro ij
    by_cases hij : ij.1=ij.2
    · have he : P ij=(fun _=>False) := by funext f; simp [P,hij]
      rw [he]
      simp [prob] <;> positivity
    · have hle := prob_union (univ : Finset (Fin L→X)) U
        (fun r f=>Evt r (f ij.1)∧Evt r (f ij.2))
      have hP' : P ij=(fun f=>∃ r∈U,Evt r (f ij.1)∧Evt r (f ij.2)) := by funext f; simp [P,hij]
      rw [hP']
      have hs : (∑ r∈U,prob (univ : Finset (Fin L→X))
          (fun f=>Evt r (f ij.1)∧Evt r (f ij.2))) = q^2/U.card := by
        calc
          _ = ∑ _r∈U,(q/U.card)^2 := by
            apply sum_congr rfl
            intro r hr
            have hh := independentPairEvents (I:=Fin L) (X:=X) ij.1 ij.2 hij (Evt r) (Evt r)
            calc
              _ = prob (univ : Finset X) (Evt r) * prob (univ : Finset X) (Evt r) := by
                convert! hh using 1
                all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
              _ = _ := by rw [hprob r hr]; ring
          _ = (U.card:ℝ)*(q/U.card)^2 := by rw [sum_const,nsmul_eq_mul]
          _ = q^2/U.card := by field_simp [ne_of_gt hUc] <;> ring
      exact hle.trans_eq hs
  have h := prob_union (univ : Finset (Fin L→X)) (univ : Finset (Fin L×Fin L)) P
  have hEvent : (fun f:Fin L→X=>∃ i j:Fin L, i≠j∧∃ r∈U,Evt r (f i)∧Evt r (f j)) =
      (fun f=>∃ ij∈(univ : Finset (Fin L×Fin L)),P ij f) := by
    funext f
    simp [P,Prod.exists]
  rw [hEvent]
  refine h.trans ?_
  calc
    _ ≤ ∑ _ij:(Fin L×Fin L),q^2/U.card := sum_le_sum fun ij _=>hP ij
    _ = _ := by simp [Fintype.card_prod]; ring

/-- A union of two bad events with both probabilities at most 1/100 leaves
at least 98 percent of the conditioned probability mass. -/
theorem twoGoodEvents {X : Type} [Fintype X] [Nonempty X] (P Q : X→Prop)
    (hP : prob (univ : Finset X) P≤1/100) (hQ : prob (univ : Finset X) Q≤1/100) :
    (98/100:ℝ)≤prob (univ : Finset X) (fun x=>¬P x∧¬Q x) := by
  have hbad := (prob_or (univ:Finset X) P Q).trans (add_le_add hP hQ)
  have hpart := probabilityComplement (fun x=>P x∨Q x)
  simp only [not_or] at hpart
  linarith

#print axioms conditionalProduct
#print axioms uniformCollisionBound
#print axioms twoGoodEvents
end FregeAppendixC

