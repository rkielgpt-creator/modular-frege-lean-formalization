module

public import TheoremP.PrimeEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absorbing the explicit errors

Use one auxiliary number y. The hypotheses B y³ ≤ T τ² and B τ ≥ 1 yield
T τ³ ≥ y³. Each logarithmic loss is bounded by y or a constant multiple,
and all positive contributions fit in 100 B τ y².
-/

noncomputable section
namespace TheoremP.PrimeTilt
open Real

private lemma root_bounds {T τ : ℝ} (hT : 1 ≤ T) (hτ : 0 < τ) (h : 1 ≤ T * τ^3) :
    1 / cubeRoot T ≤ τ ∧ 1 / √T ≤ τ ∧ 1 / T^2 ≤ τ := by
  have hT₀ : 0 < T := by linarith
  have hc : 1 ≤ cubeRoot T := Real.one_le_rpow hT (by norm_num)
  have hc₀ : 0 < cubeRoot T := by linarith
  have hc3 : (cubeRoot T)^3 = T := by
    rw [cubeRoot, ← Real.rpow_mul_natCast hT₀.le]
    norm_num
  have hcτ : 1 ≤ cubeRoot T * τ := by
    by_contra! hn
    have hh : 1 ≤ (cubeRoot T * τ)^3 := by rw [mul_pow, hc3]; exact h
    have hpos : 0 < (cubeRoot T * τ)^2 + cubeRoot T * τ + 1 := by positivity
    linarith only [hh, mul_pos (sub_pos.mpr hn) hpos]
  have h₁ : 1 / cubeRoot T ≤ τ := (div_le_iff₀ hc₀).mpr (by linarith)
  have h₂ : cubeRoot T ≤ √T := by
    rw [cubeRoot, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h₃ : cubeRoot T ≤ T^2 := by
    calc
      cubeRoot T ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      _ ≤ T^2 := by rw [Real.rpow_one]; nlinarith
  exact ⟨h₁, (one_div_le_one_div_of_le hc₀ h₂).trans h₁,
    (one_div_le_one_div_of_le hc₀ h₃).trans h₁⟩

private lemma eps_bounds {T y τ : ℝ} (hT : 1 ≤ T) (hy : 1 ≤ y)
    (hl : 1 ≤ log T) (hly : log T ≤ y) (hτ : 0 < τ) (ht : 1 ≤ T * τ^3) :
    ε T ≤ 11 * y * τ ∧ ε' T ≤ 11 * y * τ := by
  have hT₀ : 0 < T := by linarith
  have hy₀ : 0 < y := by linarith
  have hc : 1 ≤ cubeRoot T := Real.one_le_rpow hT (by norm_num)
  have hc₀ : 0 < cubeRoot T := by linarith
  obtain ⟨h₁, -, h₃⟩ := root_bounds hT hτ ht
  have hp : (9 * log T) ^ (2/3 : ℝ) ≤ 9 * y := by
    calc
      _ ≤ (9 * log T) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ 9 * y := by rw [Real.rpow_one]; linarith
  have hm : (m₀ T : ℝ) ≤ 9 * y * cubeRoot T + 1 := by
    have hlog₀ : 0 < log T := by linarith
    unfold m₀
    have hh := Nat.ceil_lt_add_one
      (show 0 ≤ (9 * log T) ^ (2/3 : ℝ) * cubeRoot T by positivity)
    linarith only [hh, mul_le_mul_of_nonneg_right hp hc₀.le]
  have hm' : 39/100 * ((m₀ T : ℝ) + 3) / (cubeRoot T)^2 +
      (39/100) / (cubeRoot T)^2 ≤ 6 * y * (1 / cubeRoot T) := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6 * y * cubeRoot T := by
        linarith only [hm, one_le_mul_of_one_le_of_one_le hy hc]
      _ = _ := by field_simp
  have hε : ε' T ≤ 11 * y * τ := by
    have h5 : 5 / T^2 ≤ 5 * τ := by
      calc
        5 / T^2 = 5 * (1 / T^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by norm_num)
    have h6 := hm'.trans (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 6 * y by positivity))
    unfold ε' ε
    linarith only [h6, h5, le_mul_of_one_le_left hτ.le hy]
  have hle : ε T ≤ ε' T := by unfold ε'; exact le_add_of_nonneg_right (by positivity)
  exact ⟨hle.trans hε, hε⟩

private lemma log_prefactor {T B y : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hBT : B ≤ T) (hy : 100000 ≤ y) (hly : log T ≤ y) :
    log (454 * T * (1 + B)^2) ≤ 6 * y := by
  have hT₀ : 0 < T := by linarith
  have hB₀ : 0 < B := by linarith
  have h454 : log 454 ≤ 454 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hB' := Real.log_le_log (show 0 < 1+B by positivity) (show 1+B ≤ 2*T by linarith)
  rw [Real.log_mul (by norm_num) hT₀.ne'] at hB'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hT₀.ne']
  norm_num only [Nat.cast_ofNat]
  linarith

private lemma errors {T B τ y : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hτ : 0 < τ) (hy : 100000 ≤ y) (hl : 1 ≤ log T) (hly : log T ≤ y)
    (hBT : B ≤ T) (ht : 1 ≤ T * τ^3) (hscale : B ≤ T * τ^2) :
    E₀ T B + E₁ T B τ + E₂ T B τ ≤ 70 * (B * τ * y^2) := by
  have hT₀ : 0 < T := by linarith
  have hB₀ : 0 < B := by linarith
  have hy₀ : 0 < y := by linarith
  have hy₁ : 1 ≤ y := by linarith
  have hs : √B / √T ≤ τ := by
    rw [div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hT₀.le]
    linarith
  have ht' := (root_bounds hT hτ ht).2.1
  have hb : B / (τ * T) ≤ τ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlb := (Real.log_le_log hB₀ hBT).trans hly
  obtain ⟨he, he'⟩ := eps_bounds hT hy₁ hl hly hτ ht
  have hmul {e z : ℝ} (he₀ : e ≤ 11 * y * τ) (hz : 0 ≤ z) (hz' : z ≤ 2 * y) :
      e * B * z ≤ 22 * (B * τ * y^2) := by
    calc
      _ ≤ 11 * y * τ * B * (2 * y) := mul_le_mul
        (mul_le_mul_of_nonneg_right he₀ hB₀.le) hz' hz (by positivity)
      _ = _ := by ring
  have h₀ := hmul he' (show 0 ≤ 3/2 + log B by linarith [Real.log_nonneg hB]) (by linarith)
  have h₂ := hmul he (show 0 ≤ 12/5 + log T by linarith) (by linarith)
  have h₁ : E₁ T B τ ≤ 4 * (B * τ * y^2) := by
    calc
      E₁ T B τ ≤ (2*y)^2 * B^2 / (τ * T) := by
        unfold E₁
        have hh : 0 ≤ 5 + log T := by linarith
        gcongr
        linarith
      _ = (4 * B * y^2) * (B / (τ * T)) := by ring
      _ ≤ (4 * B * y^2) * τ := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hy2 : B * τ ≤ B * τ * y^2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  unfold E₀ E₂
  linarith only [h₀, h₁, h₂, hy2, mul_le_mul_of_nonneg_left hs hB₀.le,
    mul_le_mul_of_nonneg_left ht' hB₀.le, show 0 ≤ B * τ by positivity]

/-- Finite scalar comparison. The first two conclusions are H1 and H2. -/
theorem absorb {T B s₀ τ y : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/5) (hs : s₀ ≤ 2 * B)
    (hy : 100000 ≤ y) (hl : 1 ≤ log T) (hly : log T ≤ y)
    (hb : 1 ≤ B * τ) (hc : B * y^3 ≤ T * τ^2) :
    20 * log T ≤ T * τ^3 ∧ B ≤ τ * T / (16 * log T) ∧
      factor T B s₀ τ ≤ exp (-(T * τ^3) / 32) := by
  have hT₀ : 0 < T := by linarith
  have hB₀ : 0 < B := by linarith
  have hy₀ : 0 < y := by linarith
  have hl₀ : 0 < log T := by linarith
  have hy2 : 20 ≤ y^2 := by nlinarith
  have hy3 : 20 * y ≤ y^3 := by
    linarith only [mul_le_mul_of_nonneg_right hy2 hy₀.le]
  have htc : B * τ * y^3 ≤ T * τ^3 := by
    linarith only [mul_le_mul_of_nonneg_right hc hτ.le]
  have ht3 : y^3 ≤ T * τ^3 :=
    (le_mul_of_one_le_left (by positivity) hb).trans htc
  have hscale : B ≤ T * τ^2 :=
    (le_mul_of_one_le_right hB₀.le (by linarith : 1 ≤ y^3)).trans hc
  have ht2 : τ^2 ≤ τ := by nlinarith
  have hBT : B ≤ T := by
    linarith only [hscale, mul_le_mul_of_nonneg_left (show τ^2 ≤ 1 by linarith) hT₀.le]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hc, mul_le_mul_of_nonneg_left (show 16 * log T ≤ y^3 by linarith) hB₀.le,
      mul_le_mul_of_nonneg_left ht2 hT₀.le]
  have hlog := log_prefactor hT hB hBT hy hly
  have he := errors hT hB hτ hy hl hly hBT (by linarith) hscale
  have hy' : y ≤ B * τ * y^2 := by
    exact le_trans (by nlinarith : y ≤ y^2) (le_mul_of_one_le_left (by positivity) hb)
  have hb' : B * τ ≤ B * τ * y^2 := le_mul_of_one_le_right (by positivity) (by linarith)
  have ht' : 100000 * (B * τ * y^2) ≤ T * τ^3 := by
    linarith only [htc, mul_le_mul_of_nonneg_right hy (show 0 ≤ B * τ * y^2 by positivity)]
  unfold factor
  rw [← Real.exp_log (show 0 < 454 * T * (1+B)^2 by positivity), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hlog, he, hy', hb', ht', mul_le_mul_of_nonneg_left hs hτ.le, hy₀]

end TheoremP.PrimeTilt
