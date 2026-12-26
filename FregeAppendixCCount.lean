module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset
noncomputable section
namespace FregeAppendixC

set_option autoImplicit false
set_option maxHeartbeats 500000

def assignments {α : Type} [Fintype α] {k : ℕ} (A : Fin k → Finset α) :
    Finset (Fin k → α) :=
  univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ A i

theorem assignmentLower {α : Type} [Fintype α] (b k : ℕ)
    (A : Fin k → Finset α) (hA : ∀ i, b+k ≤ (A i).card) :
    b^k ≤ (assignments A).card := by
  induction k with
  | zero =>
    have hn : (assignments A).Nonempty := by
      let f : Fin 0 → α := fun i => Fin.elim0 i
      refine ⟨f,?_⟩
      simp only [assignments,mem_filter,mem_univ,true_and]
      exact ⟨fun i => Fin.elim0 i,fun i=>Fin.elim0 i⟩
    simpa using card_pos.mpr hn
  | succ k ih =>
    let T : Fin k → Finset α := fun i => A i.succ
    let G := assignments T
    let avail : (Fin k → α) → Finset α := fun f =>
      A 0 \ univ.image f
    let D := G.sigma avail
    let F : Sigma (fun _ : Fin k → α => α) → (Fin (k+1) → α) :=
      fun z => Fin.cons z.2 z.1
    have hT : ∀ i, b+k ≤ (T i).card := by
      intro i
      dsimp [T]
      have := hA i.succ
      omega
    have hG : b^k ≤ G.card := ih T hT
    have hAvail : ∀ f ∈ G, b ≤ (avail f).card := by
      intro f hf
      have h1 := hA 0
      have h2 : (univ.image f : Finset α).card ≤ k := by
        simpa using (Finset.card_image_le (s:=univ) (f:=f))
      have h3 : (A 0).card ≤ (avail f).card + (univ.image f : Finset α).card :=
        Finset.card_le_card_sdiff_add_card
      omega
    have hD : G.card*b ≤ D.card := by
      change G.card*b ≤ (G.sigma avail).card
      rw [Finset.card_sigma]
      calc
        _ = ∑ _f ∈ G, b := by simp
        _ ≤ _ := Finset.sum_le_sum hAvail
    have hInj : Function.Injective F := by
      intro x y h
      have h0 := congrFun h (0 : Fin (k+1))
      have hs : x.1=y.1 := by
        funext i
        exact congrFun h i.succ
      have hsecond : x.2 = y.2 := h0
      cases x with
      | mk f a =>
        cases y with
        | mk g c =>
          simp at hs hsecond
          subst g
          subst c
          rfl
    have hsub : D.image F ⊆ assignments A := by
      intro h hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      obtain ⟨hf,ha⟩ := mem_sigma.mp hz
      have hG' : Function.Injective z.1 ∧ ∀ i, z.1 i ∈ T i := by
        simpa [G,assignments] using hf
      have ha' : z.2 ∈ A 0 ∧ z.2 ∉ univ.image z.1 := mem_sdiff.mp ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      constructor
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            exfalso
            apply ha'.2
            exact mem_image.mpr ⟨j,mem_univ _,by simpa [F] using hij.symm⟩
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            exfalso
            apply ha'.2
            exact mem_image.mpr ⟨i,mem_univ _,by simpa [F] using hij⟩
          | succ j =>
            exact congrArg Fin.succ (hG'.1 (by simpa [F] using hij))
      · intro i
        cases i using Fin.cases with
        | zero => simpa [F] using ha'.1
        | succ i => simpa [F,T] using hG'.2 i
    calc
      b^(k+1) = b^k*b := by ring
      _ ≤ G.card*b := Nat.mul_le_mul_right b hG
      _ ≤ D.card := hD
      _ = (D.image F).card := (Finset.card_image_of_injective D hInj).symm
      _ ≤ (assignments A).card := Finset.card_le_card hsub

#print axioms assignmentLower
end FregeAppendixC

