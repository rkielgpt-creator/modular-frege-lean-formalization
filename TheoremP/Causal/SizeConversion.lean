module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# A finite logarithmic estimate gives an explicit exponential bound

With e > 0, the cutoff N ≥ A · 24^e makes the subtractive 2 at most
half of (N/A)^(1/e) / 6. This argument also excludes S = 0, where
Lean's real logarithm would otherwise be zero.
-/
noncomputable section
namespace TheoremP.Mobius.Stage

theorem written_size_conversion {A N S e : ℕ} (hA : 0 < A) (he : 0 < e)
    (hN : A * 24^e ≤ N)
    (h : ((N : ℝ) / (A : ℝ)) ^ ((e : ℝ)⁻¹) / 6 - 2 < Real.logb 2 (S : ℝ)) :
    (2 : ℝ) ^ ((12 * (A : ℝ)^((e : ℝ)⁻¹))⁻¹ * (N : ℝ)^((e : ℝ)⁻¹)) < (S : ℝ) := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast hA
  have h₁ : (24 : ℝ)^e ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ ha, mul_comm]
    exact_mod_cast hN
  have h₂ : (24 : ℝ) ≤ ((N : ℝ) / A) ^ ((e : ℝ)⁻¹) := by
    have hr := Real.rpow_le_rpow (by positivity) h₁
      (show (0:ℝ) ≤ (e : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 24) he.ne'] at hr
  have hS : 0 < (S : ℝ) := by
    rcases Nat.eq_zero_or_pos S with hs | hs
    · rw [hs, Nat.cast_zero, Real.logb_zero] at h
      linarith
    · exact_mod_cast hs
  apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) hS).mp
  calc
    _ = ((N : ℝ) / A) ^ ((e : ℝ)⁻¹) / 12 := by
      rw [Real.div_rpow (Nat.cast_nonneg N) ha.le, mul_inv]
      simp only [div_eq_mul_inv]
      ring
    _ < _ := by linarith

end TheoremP.Mobius.Stage
