module

public import FregeAppendixCConstants
public import FregeAppendixCProbTools
public import FregeAppendixCPair
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Classical Finset Real Filter
open scoped Topology
noncomputable section
namespace FregeAppendixC
open TheoremP.Light TheoremP.Mobius.Stage
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

theorem eventualPolyExp (c : ℝ) (d : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ T₀ : ℕ, ∀ T≥T₀, c*(T:ℝ)^d<exp (a*T) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) a ha
  have h' : Tendsto (fun x:ℝ=>c*x^d*exp (-a*x)) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast,mul_assoc] using h.const_mul c
  have hN := h'.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (hN.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨T₀,?_⟩
  intro T hT
  have hh := hT₀ T hT
  change c*(T:ℝ)^d*exp (-a*(T:ℝ))<1 at hh
  rw [show -a*(T:ℝ)=-(a*(T:ℝ)) by ring,exp_neg,←div_eq_mul_inv] at hh
  exact (div_lt_one (exp_pos _)).1 hh

theorem logTwoLower : (1/2:ℝ)≤log 2 := by
  have h:=log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by positivity)
  rw [log_inv] at h
  norm_num at h
  linarith

theorem twentiethExponent (t:ℕ) (ht:100≤t) :
    exp ((t:ℝ)/50)≤(2:ℝ)^(t/20) := by
  have hdiv : (t:ℝ)/20-1≤((t/20:ℕ):ℝ) := by
    have h : t≤20*(t/20)+20 := by omega
    have hR : (t:ℝ)≤20*((t/20:ℕ):ℝ)+20 := by exact_mod_cast h
    linarith
  have htR : 100≤(t:ℝ) := by exact_mod_cast ht
  rw [←Real.exp_log (by positivity : 0<(2:ℝ)^(t/20)),Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg (t/20))
  linarith

theorem coverGrowth (t : ℕ) (lam : ℝ) (ht:2000≤t)
    (hlam:lam≤(1/2^42:ℝ)*t) :
    exp ((t:ℝ)/100)≤(2:ℝ)^(t/20)*(exp (-(2^35:ℝ)*lam-2)/3) := by
  have hdiv : (t:ℝ)/20-1≤((t/20:ℕ):ℝ) := by
    have h : t≤20*(t/20)+20:=by omega
    have hR : (t:ℝ)≤20*((t/20:ℕ):ℝ)+20:=by exact_mod_cast h
    linarith
  have htR : (2000:ℝ)≤t := by exact_mod_cast ht
  have hlam35 : (2^35:ℝ)*lam≤(t:ℝ)/128 := by nlinarith
  have h1 : exp ((t:ℝ)/40-1/2)≤(2:ℝ)^(t/20) := by
    rw [←exp_log (by positivity : 0<(2:ℝ)^(t/20)),log_pow]
    apply exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg (t/20))
    linarith
  have h3 : (3:ℝ)≤exp 2 := by linarith [add_one_le_exp (2:ℝ)]
  have h3' : exp (-2)≤1/3 := by rw [exp_neg,one_div]; exact inv_anti₀ (by norm_num) h3
  calc
    _ ≤ exp ((t:ℝ)/40-1/2-(2^35:ℝ)*lam-2-2) := exp_le_exp.mpr (by linarith)
    _ = exp ((t:ℝ)/40-1/2)*exp (-(2^35:ℝ)*lam-2)*exp (-2) := by
      rw [←exp_add,←exp_add] <;> congr 1 <;> ring
    _ ≤ (2:ℝ)^(t/20)*exp (-(2^35:ℝ)*lam-2)*(1/3) := by gcongr
    _ = _ := by ring

theorem trialCountUpper (t w L : ℕ) (lam p : ℝ) (ht:2000≤t)
    (hlam:lam≤(1/2^42:ℝ)*t) (hlamp:0<lam) (hp:0<p) (hp8:(1/8:ℝ)^w≤p)
    (hL:(L:ℝ)≤(2^34:ℝ)*lam/p+1) :
    L≤t*8^w := by
  have hp8' : p⁻¹≤(8:ℝ)^w := by
    have hh := inv_anti₀ (by positivity : 0<(1/8:ℝ)^w) hp8
    simpa [one_div,inv_pow] using hh
  have h8one : 1≤(8:ℝ)^w := one_le_pow₀ (by norm_num : (1:ℝ)≤8)
  have hlam34 : (2^34:ℝ)*lam≤(t:ℝ)/256 := by nlinarith
  have ht1 : (2000:ℝ)≤t := by exact_mod_cast ht
  have hLt : (L:ℝ)≤(t:ℝ)*(8:ℝ)^w := by
    calc
      _ ≤ (2^34:ℝ)*lam/p+1 := hL
      _ ≤ ((2^34:ℝ)*lam)*(8:ℝ)^w+1 := by
        rw [div_eq_mul_inv]
        exact add_le_add (mul_le_mul_of_nonneg_left hp8' (by positivity : 0≤(2^34:ℝ)*lam)) (le_refl 1)
      _ ≤ (((2^34:ℝ)*lam)+1)*(8:ℝ)^w := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast hLt

/-- Uniform eventual size and simultaneous-coverage budgets for the original
paper's polynomially bounded n. The parameter a bounds n by t^a. -/
theorem appendixBudgets (a : ℕ) :
    ∃ T₀:ℕ, ∀ r M n b L:ℕ, let t:=6*(r+1); let w:=t/100;
      let lam:ℝ:=(M:ℝ)/n; let q:=exp (-(2^35:ℝ)*lam-2)/3;
      T₀≤t → 0<n → n≤M → b≤n → n≤t^a →
      lam≤(1/2^42:ℝ)*t → L≤t*8^w →
      2^(t/20)*(L*(w*M+2)+1)≤2^r ∧
      (Fintype.card (AppendixPair M n b):ℝ)*exp (-((2^(t/20):ℕ):ℝ)*q)<1 := by
  obtain ⟨T₁,hT₁⟩:=eventualPolyExp 1 (a+5) (1/50) (by norm_num)
  obtain ⟨T₂,hT₂⟩:=eventualPolyExp 12 (3*(a+1)) (1/100) (by norm_num)
  refine ⟨max 2000 (max T₁ T₂),?_⟩
  intro r M n b L t w lam q ht hn hnM hb hna hlam hL
  have htlarge : 2000≤t := (le_max_left _ _).trans ht
  have hT₁t : T₁≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hT₂t : T₂≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht2 : 2≤t := by omega
  have hwle : w≤t := by dsimp [w]; omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hM : M≤t^(a+1) := by
    have htR : 0≤(t:ℝ) := by positivity
    have hM1 : (M:ℝ)≤(t:ℝ)*(n:ℝ) := by
      dsimp [lam] at hlam
      have h := (div_le_iff₀ hnR).mp hlam
      have hC : (1/2^42:ℝ)≤1 := by norm_num
      have hcoef := mul_le_mul_of_nonneg_right hC htR
      have hprod := mul_le_mul_of_nonneg_right hcoef hnR.le
      simpa using h.trans hprod
    have hM2 : (M:ℝ)≤(t:ℝ)^(a+1) := by
      rw [pow_succ]
      have hh : (n:ℝ)≤(t:ℝ)^a := by exact_mod_cast hna
      exact hM1.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg t)).trans_eq (by ring))
    exact_mod_cast hM2
  have hPoly : t^(a+5)≤2^(t/20) := by
    have hL : (t:ℝ)^(a+5)≤exp ((1/50:ℝ)*t) := by simpa using (hT₁ t hT₁t).le
    have hR : exp ((1/50:ℝ)*t)≤(2:ℝ)^(t/20) := by
      convert twentiethExponent t (by omega) using 2 <;> ring
    exact_mod_cast hL.trans hR
  have hwM : w*M≤t^(a+2) := by
    rw [show a+2=a+1+1 by omega,pow_succ]
    exact (Nat.mul_le_mul hwle hM).trans_eq (by ring)
  have htPow : 2≤t^(a+2) := by
    exact ht2.trans (by simpa using pow_le_pow_right₀ (show 1≤t by omega) (show 1≤a+2 by omega))
  have hSize : L*(w*M+2)+1≤t^(a+5)*8^w := by
    have h1 : w*M+2≤2*t^(a+2) := by omega
    have h2 : L*(w*M+2)≤(t*8^w)*(2*t^(a+2)) := Nat.mul_le_mul hL h1
    have h3 : (t*8^w)*(2*t^(a+2))=2*t^(a+3)*8^w := by rw [show a+3=a+2+1 by omega,pow_succ]; ring
    have hp : 1≤t^(a+3)*8^w := Nat.one_le_iff_ne_zero.mpr (by exact Nat.ne_of_gt (by positivity))
    have h4 : 2*t^(a+3)*8^w+1≤3*t^(a+3)*8^w := by
      calc
        _ ≤ 2*t^(a+3)*8^w+t^(a+3)*8^w := Nat.add_le_add_left hp _
        _ = _ := by ring
    have h5 : 3*t^(a+3)*8^w≤t^(a+5)*8^w := by
      have hsq : 3≤t^2 := (by decide : 3≤2^2).trans (Nat.pow_le_pow_left ht2 2)
      calc
        _ ≤ (t^2*t^(a+3))*8^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
        _ = _ := by rw [←pow_add]; congr 2; omega
    calc
      _ ≤ (t*8^w)*(2*t^(a+2))+1 := Nat.add_le_add_right h2 1
      _ = 2*t^(a+3)*8^w+1 := by rw [h3]
      _ ≤ 3*t^(a+3)*8^w := h4
      _ ≤ _ := h5
  constructor
  · calc
      _ ≤ 2^(t/20)*(t^(a+5)*8^w) := Nat.mul_le_mul_left _ hSize
      _ ≤ 2^(t/20)*(2^(t/20)*8^w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPoly)
      _ = 2^(2*(t/20)+3*w) := by rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [t,w] at *; omega)
  · have hPairs := AppendixPair.cardBound M n b hnM hb
    let N := Fintype.card (AppendixPair M n b)
    by_cases hN : N=0
    · simpa [N,hN]
    have hNR : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hMpos : 0<M := hn.trans_le hnM
    have hlogCard : log (N:ℝ)≤12*(t:ℝ)^(3*(a+1)) := by
      have hp : (N:ℝ)≤(6*(M:ℝ)^2)^(2*M-n) := by exact_mod_cast hPairs
      have hl := log_le_log hNR hp
      rw [log_pow] at hl
      have hlog := log_le_sub_one_of_pos (by positivity:0<6*(M:ℝ)^2)
      have he : ((2*M-n:ℕ):ℝ)≤2*(M:ℝ) := by exact_mod_cast (show 2*M-n≤2*M by omega)
      have hMreal : (M:ℝ)≤(t:ℝ)^(a+1) := by exact_mod_cast hM
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg M) hMreal 3
      rw [←pow_mul,show (a+1)*3=3*(a+1) by omega] at hpow
      have h1 := mul_le_mul_of_nonneg_left (show log (6*(M:ℝ)^2)≤6*(M:ℝ)^2 by linarith)
        (Nat.cast_nonneg (2*M-n))
      have h2 := mul_le_mul_of_nonneg_right he (by positivity : 0≤6*(M:ℝ)^2)
      calc
        _ ≤ _ := hl
        _ ≤ ((2*M-n:ℕ):ℝ)*(6*(M:ℝ)^2) := h1
        _ ≤ (2*(M:ℝ))*(6*(M:ℝ)^2) := h2
        _ = 12*(M:ℝ)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤12)
    have hsmall := hT₂ t hT₂t
    have hgrowth := coverGrowth t lam htlarge hlam
    have hsmall' : 12*(t:ℝ)^(3*(a+1))<exp ((t:ℝ)/100) := by convert hsmall using 2 <;> ring
    have hlt : log (N:ℝ)<(2^(t/20):ℝ)*q := (hlogCard.trans_lt hsmall').trans_le hgrowth
    have hlt' : log (N:ℝ)<((2^(t/20):ℕ):ℝ)*q := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hlt
    calc
      _ = exp (log (N:ℝ)-((2^(t/20):ℕ):ℝ)*q) := by
        rw [Real.exp_sub,Real.exp_log hNR,neg_mul,Real.exp_neg,div_eq_mul_inv]
      _ < exp 0 := exp_lt_exp.mpr (by linarith)
      _ = 1 := exp_zero

#print axioms eventualPolyExp
#print axioms appendixBudgets
end FregeAppendixC

