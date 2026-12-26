module

public import FregeAppendixCTermProb
public import FregeAppendixCShapeProb
public import FregeAppendixCCondition
public import FregeAppendixCConstants

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

theorem expNegSevenSmall : exp (-7)≤(1/100:ℝ) := by
  have he : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp 1]
  have h7 : (2:ℝ)^7≤exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) he 7
    rw [←exp_nat_mul] at h
    simpa using h
  rw [exp_neg]
  have hp : (100:ℝ)≤exp 7 := by norm_num at h7; linarith
  have hh := inv_anti₀ (by norm_num:(0:ℝ)<100) hp
  simpa [one_div] using hh

theorem listShapeBudget (n t M w L : ℕ) (lam p : ℝ)
    (ht:2000≤t) (hn:2^269*t^2≤n) (hw:w≤t) (hlam:lam≤(1/2^42:ℝ)*t)
    (hlamp:0<lam) (hp:0<p) (hp8:(1/8:ℝ)^w≤p)
    (hL : (L:ℝ)≤(2^34:ℝ)*lam/p+1) :
    2*(L:ℝ)*w*exp (-(n:ℝ)/2^15)≤exp (-(2^35:ℝ)*lam-2)/100 := by
  have hp8' : (p:ℝ)⁻¹≤(8:ℝ)^w := by
    have h8 : 0<(1/8:ℝ)^w := by positivity
    have hh := inv_anti₀ h8 hp8
    simpa [one_div,inv_pow] using hh
  have h8one : 1≤(8:ℝ)^w := one_le_pow₀ (by norm_num : (1:ℝ)≤8)
  have hlam34 : (2^34:ℝ)*lam≤(t:ℝ)/256 := by
    nlinarith
  have ht1 : 1≤(t:ℝ) := by exact_mod_cast (show 1≤t by omega)
  have htR : (2000:ℝ)≤t := by exact_mod_cast ht
  have hLt : (L:ℝ)≤(t:ℝ)*(8:ℝ)^w := by
    calc
      _ ≤ (2^34:ℝ)*lam/p+1 := hL
      _ ≤ ((2^34:ℝ)*lam)*(8:ℝ)^w+1 := by
        rw [div_eq_mul_inv]
        exact add_le_add (mul_le_mul_of_nonneg_left hp8' (by positivity : 0≤(2^34:ℝ)*lam)) (le_refl 1)
      _ ≤ (((2^34:ℝ)*lam)+1)*(8:ℝ)^w := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hExp1 : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp 1]
  have hExp8 : (8:ℝ)≤exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hExp1 3
    rw [←exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hExpT : (t:ℝ)≤exp (t:ℝ) := by linarith [Real.add_one_le_exp (t:ℝ)]
  have hExpW : (8:ℝ)^w≤exp (3*(w:ℝ)) := by
    have h := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤8) hExp8 w
    rw [←exp_nat_mul] at h
    simpa [mul_comm] using h
  have hwR : (w:ℝ)≤t := by exact_mod_cast hw
  have hcoef : 2*(L:ℝ)*w≤exp (6*(t:ℝ)) := by
    calc
      _ ≤ 2*(t:ℝ)*(8:ℝ)^w*t := by
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left hLt (show (0:ℝ)≤2 by norm_num))
          hwR (Nat.cast_nonneg w) (by positivity : 0≤2*((t:ℝ)*(8:ℝ)^w))
        exact hh.trans_eq (by ring)
      _ = 2*(t:ℝ)*(t:ℝ)*(8:ℝ)^w := by ring
      _ ≤ exp 1*exp (t:ℝ)*exp (t:ℝ)*exp (3*(w:ℝ)) := by
        gcongr
      _ = exp (1+2*(t:ℝ)+3*(w:ℝ)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hnR : (2^269:ℝ)*(t:ℝ)^2≤n := by exact_mod_cast hn
  have hlam35 : (2^35:ℝ)*lam≤(t:ℝ)/128 := by nlinarith
  have hexp : 6*(t:ℝ)-(n:ℝ)/2^15≤-(2^35:ℝ)*lam-2-7 := by
    have ht2 : (t:ℝ)≤(t:ℝ)^2 := by nlinarith
    have hconst : (8:ℝ)*2^15≤2^269 := by norm_num
    have h1 := mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ)≤2^269)
    have hlarge : 8*(t:ℝ)≤(n:ℝ)/2^15 := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2^15)).2
      calc
        _ = (8*2^15)*(t:ℝ) := by ring
        _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ _ := hnR
    linarith
  calc
    _ ≤ exp (6*(t:ℝ))*exp (-(n:ℝ)/2^15) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = exp (6*(t:ℝ)-(n:ℝ)/2^15) := by rw [←exp_add] <;> congr 1 <;> ring
    _ ≤ exp (-(2^35:ℝ)*lam-2-7) := exp_le_exp.mpr hexp
    _ = exp (-(2^35:ℝ)*lam-2)*exp (-7) := by rw [←exp_add] <;> congr 1 <;> ring
    _ ≤ exp (-(2^35:ℝ)*lam-2)/100 := by
      have h := mul_le_mul_of_nonneg_left expNegSevenSmall (by positivity:0≤exp (-(2^35:ℝ)*lam-2))
      linarith


#print axioms listShapeBudget
end FregeAppendixC
