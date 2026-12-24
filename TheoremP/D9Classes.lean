module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Class selection (referee's line B3, first part)

MixedSwitching §Class selection: class `i` is selected when both
`h_i > c P_i / (C t)` and `h_i 2^{-i} > c / (C (i+1)^2)`.  A free vertex of class `i` has
free degree at most `8 · 2^{-i} n` (second sampling property), so the non-selected classes
contribute at most `8 n (c/(C t) Σ 2^{-i} P_i + c/C Σ 1/(i+1)^2) ≤ c n / 2` free edges when
`Σ 2^{-i} P_i ≤ 16384 t` and `C ≥ 2^24`.

* `sum_inv_sq_le`: `Σ_{i ∈ S} 1/(i+1)^2 ≤ 2` for every finite `S ⊆ ℕ`.
* `nonselected_le`: the displayed bound.
* `choose_le_exp`, `prod_choose_le`, `prod_choose_le_half`: the product of binomials for the
  class data is at most `(e² D)^{a'}`, `D = C t / c` (the note has `2e` in place of `e²`).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
namespace TheoremP.D9Classes
open Finset

lemma sum_range_inv_sq (N : ℕ) :
    ∑ i ∈ range (N+1), (1:ℝ)/((i:ℝ)+1)^2 ≤ 2 - 1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have key : (1:ℝ)/(((N+1:ℕ):ℝ)+1)^2 ≤ 1/((N:ℝ)+1) - 1/(((N+1:ℕ):ℝ)+1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le (S : Finset ℕ) : ∑ i ∈ S, (1:ℝ)/((i:ℝ)+1)^2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ range (N+1) := by
    refine ⟨S.sup id, fun i hi => mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact le_sup (f := id) hi
  have h1 := sum_le_sum_of_subset_of_nonneg hN
    (f := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) (fun i _ _ => by positivity)
  have h2 := sum_range_inv_sq N
  have : (0:ℝ) ≤ 1/((N:ℝ)+1) := by positivity
  linarith

/-- **Non-selected classes contribute at most `c n / 2` free edges.** -/
theorem nonselected_le (S : Finset ℕ) (h P : ℕ → ℝ) {c C t n : ℝ}
    (hP : ∀ i ∈ S, 0 ≤ P i)
    (hc : 0 ≤ c) (hC : 2^24 ≤ C) (ht : 0 < t) (hn : 0 ≤ n)
    (hns : ∀ i ∈ S, h i ≤ c * P i / (C*t) ∨ h i * (1/2)^i ≤ c / (C*((i:ℝ)+1)^2))
    (hsum : ∑ i ∈ S, (1/2:ℝ)^i * P i ≤ 16384 * t) :
    ∑ i ∈ S, h i * (8 * (1/2:ℝ)^i * n) ≤ c * n / 2 := by
  have hC0 : (0:ℝ) < C := lt_of_lt_of_le (by norm_num) hC
  have hterm : ∀ i ∈ S, h i * (8 * (1/2:ℝ)^i * n) ≤
      8*n*(c/(C*t)) * ((1/2:ℝ)^i * P i) + 8*n*(c/C) * (1/((i:ℝ)+1)^2) := by
    intro i hi
    have hp : (0:ℝ) ≤ (1/2:ℝ)^i := by positivity
    have a1 : (0:ℝ) ≤ 8*n*(c/(C*t)) * ((1/2:ℝ)^i * P i) :=
      mul_nonneg (by positivity) (mul_nonneg hp (hP i hi))
    have a2 : (0:ℝ) ≤ 8*n*(c/C) * (1/((i:ℝ)+1)^2) := by positivity
    rcases hns i hi with h1 | h2
    · have : h i * (8 * (1/2:ℝ)^i * n) ≤ (c * P i / (C*t)) * (8 * (1/2:ℝ)^i * n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have e : (c * P i / (C*t)) * (8 * (1/2:ℝ)^i * n) =
          8*n*(c/(C*t)) * ((1/2:ℝ)^i * P i) := by ring
      linarith
    · have : (h i * (1/2:ℝ)^i) * (8*n) ≤ (c / (C*((i:ℝ)+1)^2)) * (8*n) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have e : (c / (C*((i:ℝ)+1)^2)) * (8*n) = 8*n*(c/C) * (1/((i:ℝ)+1)^2) := by
        field_simp
      have e' : h i * (8 * (1/2:ℝ)^i * n) = (h i * (1/2:ℝ)^i) * (8*n) := by ring
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have b1 : 8*n*(c/(C*t)) * ∑ i ∈ S, (1/2:ℝ)^i * P i ≤ 8*n*(c/(C*t)) * (16384*t) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have b2 : 8*n*(c/C) * ∑ i ∈ S, (1:ℝ)/((i:ℝ)+1)^2 ≤ 8*n*(c/C) * 2 :=
    mul_le_mul_of_nonneg_left (sum_inv_sq_le S) (by positivity)
  have e1 : 8*n*(c/(C*t)) * (16384*t) + 8*n*(c/C) * 2 = (c*n) * (131088/C) := by
    field_simp; ring
  have e2 : (131088:ℝ)/C ≤ 1/2 := by
    rw [div_le_div_iff₀ hC0 (by norm_num)]
    linarith
  have := mul_le_mul_of_nonneg_left e2 (mul_nonneg hc hn)
  linarith

/-! ## The class data: product of binomials -/

open Real in
/-- `C(P, a) ≤ (e P / a)^a` for `a ≥ 1`. -/
lemma choose_le_exp (P a : ℕ) (ha : 1 ≤ a) :
    (P.choose a : ℝ) ≤ (exp 1 * P / a)^a := by
  have aR : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (P.choose a : ℝ) ≤ (P:ℝ)^a / a.factorial := Nat.choose_le_pow_div a P
  have h2 : (a:ℝ)^a / a.factorial ≤ exp a := Real.pow_div_factorial_le_exp _ aR.le _
  have hf : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have h3 : (1:ℝ) / a.factorial ≤ exp a / (a:ℝ)^a := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (P.choose a : ℝ) ≤ (P:ℝ)^a * (1 / a.factorial) := by rw [mul_one_div]; exact h1
    _ ≤ (P:ℝ)^a * (exp a / (a:ℝ)^a) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (exp 1 * P / a)^a := by
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
      ring

open Real in
/-- **The class data cost `O(a')` bits.**  If the selected populations satisfy
`P_i ≤ D h_i` (`D = C t / c`) and `a_i ≥ 1` centres are recorded from class `i`, then
`∏ C(P_i, a_i) ≤ (e D)^{a'} exp (Σ h_i − a')` with `a' = Σ a_i`. -/
theorem prod_choose_le {ι : Type} (S : Finset ι) (P a : ι → ℕ) (h : ι → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hh : ∀ i ∈ S, 0 ≤ h i) (ha : ∀ i ∈ S, 1 ≤ a i) (hPh : ∀ i ∈ S, (P i : ℝ) ≤ D * h i) :
    (∏ i ∈ S, ((P i).choose (a i) : ℝ)) ≤
      (exp 1 * D)^(∑ i ∈ S, a i) * exp (∑ i ∈ S, h i - ∑ i ∈ S, (a i : ℝ)) := by
  have hterm : ∀ i ∈ S, ((P i).choose (a i) : ℝ) ≤
      (exp 1 * D)^(a i) * exp (h i - a i) := by
    intro i hi
    have aR : (0:ℝ) < a i := by exact_mod_cast ha i hi
    have hh : (0:ℝ) ≤ h i := hh i hi
    refine (choose_le_exp (P i) (a i) (ha i hi)).trans ?_
    have h1 : exp 1 * P i / a i ≤ (exp 1 * D) * (h i / a i) := by
      rw [show (exp 1 * D) * (h i / a i) = exp 1 * (D * h i) / a i by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hPh i hi) (exp_pos 1).le) aR.le
    have h2 : h i / a i ≤ exp (h i / a i - 1) := by
      have := Real.add_one_le_exp (h i / a i - 1)
      linarith
    have h3 : (h i / a i)^(a i) ≤ exp (h i - a i) := by
      have := pow_le_pow_left₀ (by positivity) h2 (a i)
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    calc (exp 1 * P i / a i)^(a i) ≤ ((exp 1 * D) * (h i / a i))^(a i) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (exp 1 * D)^(a i) * (h i / a i)^(a i) := mul_pow _ _ _
      _ ≤ (exp 1 * D)^(a i) * exp (h i - a i) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hprod : (∏ i ∈ S, ((P i).choose (a i) : ℝ)) ≤
      ∏ i ∈ S, (exp 1 * D)^(a i) * exp (h i - a i) := by
    gcongr with i hi
    exact hterm i hi
  refine hprod.trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← Real.exp_sum, sum_sub_distrib]

open Real in
/-- With at least half of the selected free population recorded (`Σ h_i ≤ 2 a'`), the
product is at most `(e² D)^{a'}`. -/
theorem prod_choose_le_half {ι : Type} (S : Finset ι) (P a : ι → ℕ) (h : ι → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hh : ∀ i ∈ S, 0 ≤ h i) (ha : ∀ i ∈ S, 1 ≤ a i) (hPh : ∀ i ∈ S, (P i : ℝ) ≤ D * h i)
    (hhalf : ∑ i ∈ S, h i ≤ 2 * ∑ i ∈ S, (a i : ℝ)) :
    (∏ i ∈ S, ((P i).choose (a i) : ℝ)) ≤ (exp 1 ^ 2 * D)^(∑ i ∈ S, a i) := by
  refine (prod_choose_le S P a h hD hh ha hPh).trans ?_
  have h1 : exp (∑ i ∈ S, h i - ∑ i ∈ S, (a i : ℝ)) ≤ exp (((∑ i ∈ S, a i : ℕ) : ℝ) * 1) := by
    apply exp_le_exp.mpr
    push_cast
    linarith
  rw [Real.exp_nat_mul] at h1
  calc _ ≤ (exp 1 * D)^(∑ i ∈ S, a i) * (exp 1)^(∑ i ∈ S, a i) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (exp 1 ^ 2 * D)^(∑ i ∈ S, a i) := by rw [← mul_pow]; ring

end TheoremP.D9Classes
