module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Exact finite product-space count for lists that avoid every member of a
specified good set. The tuple may repeat elements, as in the independent
random trials of Appendix C. -/
theorem avoidCount {X : Type} [Fintype X] (L : ℕ) (G : X → Prop) :
    ((univ : Finset (Fin L → X)).filter fun f => ∀ i, ¬ G (f i)).card =
      ((univ : Finset X).filter fun x => ¬ G x).card^L := by
  let B := (univ : Finset X).filter fun x => ¬ G x
  let A := (univ : Finset (Fin L → X)).filter fun f => ∀ i, ¬ G (f i)
  let e : ↥A ≃ (Fin L → ↥B) :=
    { toFun := fun f i => ⟨f.1 i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp f.2).2 i⟩⟩
      invFun := fun f => ⟨fun i => (f i).1,mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (f i).2).2⟩⟩
      left_inv := by intro f; apply Subtype.ext; funext i; rfl
      right_inv := by intro f; funext i; apply Subtype.ext; rfl }
  have h := Fintype.card_congr e
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at h
  exact h

/-- Finite probabilistic method stated as an exact cardinal inequality.
If the union of all failure sets is smaller than the tuple space then
some tuple covers every restriction. -/
theorem finiteCover {X Y : Type} [Fintype X] [Fintype Y] (L : ℕ)
    (good : Y → X → Prop)
    (h : ∑ y : Y, (((univ : Finset X).filter fun x => ¬ good y x).card)^L <
      Fintype.card X^L) :
    ∃ f : Fin L → X, ∀ y, ∃ i, good y (f i) := by
  let bad (y : Y) := (univ : Finset (Fin L → X)).filter fun f => ∀ i, ¬ good y (f i)
  let allBad : Finset (Fin L → X) := (univ : Finset Y).biUnion bad
  have hb : allBad.card ≤ ∑ y : Y, (bad y).card := Finset.card_biUnion_le
  have hb' : ∑ y : Y, (bad y).card =
      ∑ y : Y, (((univ : Finset X).filter fun x => ¬ good y x).card)^L :=
    Finset.sum_congr rfl fun y _ => avoidCount L (good y)
  have hc : allBad.card < (univ : Finset (Fin L → X)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    exact hb.trans_lt (hb'.symm ▸ h)
  obtain ⟨f,hf,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨f,?_⟩
  intro y
  by_contra! hno
  apply hnot
  exact Finset.mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨hf,hno⟩⟩

theorem finiteCoverProb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (L : ℕ)
    (good : Y → X → Prop) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgood : ∀ y, q ≤ (((univ : Finset X).filter (good y)).card : ℝ)/Fintype.card X)
    (hbudget : (Fintype.card Y : ℝ)*exp (-(L:ℝ)*q) < 1) :
    ∃ f : Fin L → X, ∀ y, ∃ i, good y (f i) := by
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx : ∀ y : Y, (((univ : Finset X).filter fun x => ¬ good y x).card : ℝ) ≤
      (Fintype.card X : ℝ)*(1-q) := by
    intro y
    have hcount := Finset.card_filter_add_card_filter_not (s:=(univ : Finset X)) (p:=good y)
    simp only [Finset.card_univ] at hcount
    have hcast : (((univ : Finset X).filter (good y)).card : ℝ)+
        (((univ : Finset X).filter fun x => ¬ good y x).card : ℝ) = Fintype.card X :=
      by exact_mod_cast hcount
    have hh := (le_div_iff₀ hX).mp (hgood y)
    nlinarith
  have hpow : (1-q)^L ≤ exp (-(L:ℝ)*q) := by
    have h := Real.add_one_le_exp (-q)
    have h1 : 1-q ≤ exp (-q) := by linarith
    calc
      _ ≤ (exp (-q))^L := pow_le_pow_left₀ (by linarith) h1 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hbound : ∑ y : Y, (((((univ : Finset X).filter fun x => ¬ good y x).card : ℕ):ℝ)^L) <
      (Fintype.card X : ℝ)^L := by
    calc
      _ ≤ ∑ _y : Y, (Fintype.card X : ℝ)^L * (1-q)^L := by
        apply Finset.sum_le_sum
        intro y _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hx y) _
      _ = (Fintype.card Y : ℝ)*((Fintype.card X : ℝ)^L * (1-q)^L) := by simp
      _ ≤ (Fintype.card Y : ℝ)*((Fintype.card X : ℝ)^L * exp (-(L:ℝ)*q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = ((Fintype.card Y : ℝ)*exp (-(L:ℝ)*q))*(Fintype.card X : ℝ)^L := by ring
      _ < _ := by
        have := mul_lt_mul_of_pos_right hbudget (pow_pos hX L)
        simpa using this
  apply finiteCover L good
  exact_mod_cast hbound

#print axioms finiteCover
#print axioms finiteCoverProb
end FregeAppendixC

