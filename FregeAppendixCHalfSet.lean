module

public import TheoremP.LightAdditive
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The sample is a uniform half-set of a population of 2M columns.  The
published threshold is measured on the fixed retained columns D, so the
exponential bound depends on |D|, not on M. -/
theorem halfSetUpper {α : Type} [Fintype α] (M : ℕ) (hM : 0<M)
    (hcard : Fintype.card α = 2*M) (D : Finset α) :
    prob ((univ : Finset α).powersetCard M) (fun A => (3/5:ℝ)*D.card ≤ (A∩D).card) ≤
      exp (-(D.card:ℝ)/2^15) := by
  let s : Finset α := univ
  let w (x : α) : ℝ := if x ∈ D then 1 else 0
  have hs : s.card=2*M := by simp [s,hcard]
  have hsm : M ≤ s.card := by rw [hs]; omega
  have hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1 := by intro x hx; dsimp [w]; split_ifs <;> norm_num
  have hsum : ∀ A : Finset α, (∑ x ∈ A, w x) = (A∩D).card := by
    intro A
    unfold w
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
  have hmR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hmean : ((M:ℝ)/s.card) * (∑ x ∈ s, w x) ≤ (D.card:ℝ)/2 := by
    rw [hsum,show s∩D=D by simp [s],hs,Nat.cast_mul,Nat.cast_ofNat]
    field_simp <;> nlinarith
  have h := chernoff hsm (A:=1) (a:=1/40) (ν:=(D.card:ℝ)/2) (by norm_num)
    (by norm_num) w hw hmean ((3/5:ℝ)*D.card)
  simp only [hsum,div_one] at h
  refine h.trans (exp_le_exp.mpr ?_)
  have he := exp_sub_one_le (a:=1/40) (by norm_num) (by norm_num)
  have he' := mul_le_mul_of_nonneg_right he (show 0≤(D.card:ℝ)/2 by positivity)
  norm_num at he' ⊢
  linarith

theorem halfSetLower {α : Type} [Fintype α] (M : ℕ) (hM : 0<M)
    (hcard : Fintype.card α = 2*M) (D : Finset α) :
    prob ((univ : Finset α).powersetCard M) (fun A => ((A∩D).card:ℝ) ≤ (2/5:ℝ)*D.card) ≤
      exp (-(D.card:ℝ)/2^15) := by
  let S := (univ : Finset α).powersetCard M
  let low : Finset α → Prop := fun A => ((A∩D).card:ℝ) ≤ (2/5:ℝ)*D.card
  let high : Finset α → Prop := fun A => (3/5:ℝ)*D.card ≤ (A∩D).card
  have hcount : (S.filter low).card ≤ (S.filter high).card := by
    apply Finset.card_le_card_of_injOn (f:=fun A : Finset α => Aᶜ)
    · intro A hA
      obtain ⟨hAs,hAl⟩ := mem_filter.mp hA
      have hAc := (mem_powersetCard.mp hAs).2
      have hcompl : (Aᶜ : Finset α).card = M := by
        rw [Finset.card_compl,hcard,hAc]
        omega
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcompl⟩,?_⟩
      have hsd := Finset.card_sdiff_add_card_inter D A
      have hs : D \ A = Aᶜ∩D := by
        ext x
        simp [and_comm]
      rw [hs,inter_comm D A] at hsd
      change ((A∩D).card:ℝ) ≤ (2/5:ℝ)*D.card at hAl
      change (3/5:ℝ)*D.card ≤ ((Aᶜ∩D).card:ℝ)
      have hsd' : ((Aᶜ∩D).card:ℝ)+(A∩D).card=D.card := by exact_mod_cast hsd
      linarith
    · intro A hA B hB h
      simpa using congrArg (fun C : Finset α => Cᶜ) h
  have hprob : prob S low ≤ prob S high := by
    rw [prob_count,prob_count]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
  exact hprob.trans (halfSetUpper M hM hcard D)

#print axioms halfSetUpper
#print axioms halfSetLower
end FregeAppendixC

