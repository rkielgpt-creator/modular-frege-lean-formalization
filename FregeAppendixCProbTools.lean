module

public import TheoremP.SamplingTransfer
public import TheoremP.LightProb
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Classical Finset
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem probabilityComplement {X : Type} [Fintype X] [Nonempty X] (P : X→Prop) :
    prob (univ : Finset X) P + prob (univ : Finset X) (fun x=>¬P x)=1 := by
  rw [prob_count,prob_count,← add_div]
  have h := card_filter_add_card_filter_not (s:=(univ : Finset X)) P
  have hc : 0<((univ : Finset X).card:ℝ) := by
    rw [card_univ]
    exact_mod_cast Fintype.card_pos
  rw [← Nat.cast_add,h,div_self hc.ne']

theorem uniformEval {I X : Type} [Fintype I] [Fintype X] [Nonempty X] (i : I) (P : X→Prop) :
    prob (univ : Finset (I→X)) (fun f=>P (f i)) = prob (univ : Finset X) P := by
  let fiber (x:X) := (univ : Finset (I→X)).filter fun f=>f i=x
  have he : ∀ x y, (fiber x).card=(fiber y).card := by
    intro x y
    let e (f:I→X) : I→X := fun j => Equiv.swap x y (f j)
    have hinv : ∀ f, e (e f)=f := by intro f; funext j; simp [e]
    have hfxy : ∀ f∈fiber x,e f∈fiber y := by
      intro f hf
      have h : f i=x := (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨mem_univ _,by simp [e,h]⟩
    have hfyx : ∀ f∈fiber y,e f∈fiber x := by
      intro f hf
      have h : f i=y := (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨mem_univ _,by simp [e,h]⟩
    have hinj : Function.Injective e := fun a b h=>by simpa [hinv] using congrArg e h
    exact le_antisymm (card_le_card_of_injOn e hfxy hinj.injOn) (card_le_card_of_injOn e hfyx hinj.injOn)
  let c := (fiber (Classical.choice (inferInstance : Nonempty X))).card
  have hc : 0<c := by
    apply card_pos.mpr
    exact ⟨fun _=>Classical.choice (inferInstance : Nonempty X),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact prob_of_fibers _ _ (fun f:I→X=>f i) (fun _ _=>mem_univ _) hc
    (fun x _=>he x _) P

theorem uniformEvalPair {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (i j : I) (hij : i≠j) (P : X×X→Prop) :
    prob (univ : Finset (I→X)) (fun f=>P (f i,f j)) = prob (univ : Finset (X×X)) P := by
  let fiber (x:X×X) := (univ : Finset (I→X)).filter fun f=>(f i,f j)=x
  have he : ∀ x y, (fiber x).card=(fiber y).card := by
    intro x y
    let e (f:I→X) (a:I) := if a=i then Equiv.swap x.1 y.1 (f a)
      else if a=j then Equiv.swap x.2 y.2 (f a) else f a
    have hinv : ∀ f, e (e f)=f := by
      intro f
      funext a
      by_cases hi:a=i
      · simp [e,hi]
      · by_cases hj:a=j <;> simp [e,hi,hj,Ne.symm hij]
    have hfxy : ∀ f∈fiber x,e f∈fiber y := by
      intro f hf
      have h : (f i,f j)=x := (mem_filter.mp hf).2
      have h1 : f i = _ := congrArg Prod.fst h
      have h2 : f j = _ := congrArg Prod.snd h
      exact mem_filter.mpr ⟨mem_univ _,by simp [e,h1,h2,Ne.symm hij]⟩
    have hfyx : ∀ f∈fiber y,e f∈fiber x := by
      intro f hf
      have h : (f i,f j)=y := (mem_filter.mp hf).2
      have h1 : f i = _ := congrArg Prod.fst h
      have h2 : f j = _ := congrArg Prod.snd h
      exact mem_filter.mpr ⟨mem_univ _,by simp [e,h1,h2,Ne.symm hij]⟩
    have hinj : Function.Injective e := fun a b h=>by simpa [hinv] using congrArg e h
    exact le_antisymm (card_le_card_of_injOn e hfxy hinj.injOn) (card_le_card_of_injOn e hfyx hinj.injOn)
  let x : X := Classical.choice (inferInstance : Nonempty X)
  let c := (fiber (x,x)).card
  have hc : 0<c := by
    apply card_pos.mpr
    exact ⟨fun _=>x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact prob_of_fibers _ _ (fun f:I→X=>(f i,f j)) (fun _ _=>mem_univ _) hc
    (fun y _=>by
      calc
        _ = (fiber y).card := by congr 1; ext f; simp [fiber]
        _ = c := he y (x,x)) P

theorem pairEvents {X : Type} [Fintype X] [Nonempty X] (A B : X→Prop) :
    prob (univ : Finset (X×X)) (fun z=>A z.1 ∧ B z.2) =
      prob (univ : Finset X) A * prob (univ : Finset X) B := by
  have he : ((univ : Finset (X×X)).filter fun z=>A z.1 ∧ B z.2) =
      ((univ : Finset X).filter A) ×ˢ ((univ : Finset X).filter B) := by ext z; simp
  rw [prob_count,prob_count,prob_count,he,card_product,card_univ,Fintype.card_prod]
  simp only [card_univ,Nat.cast_mul]
  ring

theorem independentPairEvents {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (i j:I) (hij:i≠j) (A B:X→Prop) :
    prob (univ : Finset (I→X)) (fun f=>A (f i)∧B (f j)) =
      prob (univ : Finset X) A * prob (univ : Finset X) B := by
  rw [uniformEvalPair i j hij (fun z=>A z.1∧B z.2)]
  exact pairEvents A B

/-- The conditional sample space with all type-zero terms removed is exactly
a finite subtype. Its probability is the ordinary ratio of exact counts. -/
theorem subtypeProbability {X : Type} [Fintype X] [Nonempty X] (G P : X→Prop)
    (hG : ∃ x,G x) :
    prob (univ : Finset {x:X//G x}) (fun x=>P x.1) =
      prob (univ : Finset X) (fun x=>G x∧P x) /
        prob (univ : Finset X) G := by
  have he : ((univ : Finset {x:X//G x}).filter fun x=>P x.1).card =
      ((univ : Finset X).filter fun x=>G x∧P x).card := by
    let A := (univ : Finset {x:X//G x}).filter fun x=>P x.1
    let B := (univ : Finset X).filter fun x=>G x∧P x
    let e : ↥A ≃ ↥B :=
      {toFun:=fun x=>⟨x.1.1,mem_filter.mpr ⟨mem_univ _,x.1.2,(mem_filter.mp x.2).2⟩⟩
       invFun:=fun x=>⟨⟨x.1,(mem_filter.mp x.2).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.2).2.2⟩⟩
       left_inv:=by intro x; rfl
       right_inv:=by intro x; rfl}
    have hh := Fintype.card_congr e
    simp only [Fintype.card_coe] at hh
    exact hh
  have hc : Fintype.card {x:X//G x} = ((univ : Finset X).filter G).card := by simp [Fintype.card_subtype]
  have hX : 0<(Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hG' : 0<(((univ : Finset X).filter G).card:ℝ) := by
    exact_mod_cast (card_pos.mpr (by obtain ⟨x,hx⟩:=hG; exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))
  rw [prob_count,prob_count,prob_count,he,card_univ,hc,card_univ]
  field_simp

#print axioms independentPairEvents
#print axioms subtypeProbability
end FregeAppendixC

