module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology
noncomputable section
namespace FregePaperArithmetic
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem pow_le_of_le_root {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (h : a ≤ b ^ ((k : ℝ)⁻¹)) : a ^ k ≤ b := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh := Real.rpow_le_rpow ha h (Nat.cast_nonneg k)
  rw [Real.rpow_natCast, ← Real.rpow_mul hb, inv_mul_cancel₀ hkR, Real.rpow_one] at hh
  exact hh

theorem ontoRootBound {p d B N S V : ℕ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hclog : (Nat.clog 2 S : ℝ) ≤ Real.logb 2 S + 1)
    (hf : ∀ r : ℕ,
      B * (2^59*(d+1)*p*(6*(r+1)*(p-1))^(5*d-4)) ≤ N →
      2^30*(d+1)*(6*(r+1)*(p-1))^d ≤ V → 2^r < S) :
    min (((N : ℝ) / (2^59*(d+1)*p*B))^((↑(5*d-4) : ℝ)⁻¹))
        (((V : ℝ) / (2^30*(d+1)))^((d : ℝ)⁻¹)) / (6*((p : ℝ)-1)) - 2
      < Real.logb 2 S := by
  let r := Nat.clog 2 S
  let R : ℕ := 6*(r+1)*(p-1)
  let X : ℝ := ((N : ℝ) / (2^59*(d+1)*p*B))^((↑(5*d-4) : ℝ)⁻¹)
  let Y : ℝ := ((V : ℝ) / (2^30*(d+1)))^((d : ℝ)⁻¹)
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hpSub : 0 < (p : ℝ)-1 := by linarith
  have hD1 : 0 < (2^59*((d : ℝ)+1)*p*B) := by positivity
  have hD2 : 0 < (2^30*((d : ℝ)+1)) := by positivity
  have he : 0 < 5*d-4 := by omega
  have hmin : min X Y < (R : ℝ) := by
    by_contra! h
    have hx : (R : ℝ) ≤ X := h.trans (min_le_left X Y)
    have hy : (R : ℝ) ≤ Y := h.trans (min_le_right X Y)
    have h1 := pow_le_of_le_root (Nat.cast_nonneg R)
      (div_nonneg (Nat.cast_nonneg N) hD1.le) he hx
    have h2 := pow_le_of_le_root (Nat.cast_nonneg R)
      (div_nonneg (Nat.cast_nonneg V) hD2.le) (by omega : 0 < d) hy
    have h1' := (le_div_iff₀ hD1).mp h1
    have h2' := (le_div_iff₀ hD2).mp h2
    have h1n : B * (2^59*(d+1)*p*R^(5*d-4)) ≤ N := by
      exact_mod_cast (show (B : ℝ) * (2^59*((d : ℝ)+1)*p*(R : ℝ)^(5*d-4)) ≤ N by
        calc
          _ = (R : ℝ)^(5*d-4) * (2^59*((d : ℝ)+1)*p*B) := by ring
          _ ≤ _ := h1')
    have h2n : 2^30*(d+1)*R^d ≤ V := by
      exact_mod_cast (show (2^30*((d : ℝ)+1)*(R : ℝ)^d) ≤ V by
        calc
          _ = (R : ℝ)^d * (2^30*((d : ℝ)+1)) := by ring
          _ ≤ _ := h2')
    exact (not_lt_of_ge (Nat.le_pow_clog (by norm_num : 1 < 2) S))
      (hf r h1n h2n)
  have hR : (R : ℝ) = 6*((r : ℝ)+1)*((p : ℝ)-1) := by
    unfold R
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hdiv : min X Y / (6*((p : ℝ)-1)) < (r : ℝ)+1 := by
    apply (div_lt_iff₀ (by positivity)).2
    rw [hR] at hmin
    convert hmin using 1 <;> ring
  change min X Y / (6*((p : ℝ)-1)) - 2 < Real.logb 2 S
  change (r : ℝ) ≤ Real.logb 2 S + 1 at hclog
  linarith

abbrev coefficient (p d : ℕ) : ℕ := 2^492 * p^2 * (d+1)^2 * (p-1)^(6*d-4)

private theorem coefficientLog {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    Real.log (coefficient p d : ℝ) ≤ (d : ℝ) * (500 + 8*(p : ℝ)) := by
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hdR : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ)+1 := by positivity
  have hpow : (6*d-4 : ℕ) ≤ 6*d := by omega
  have hpowR : ((6*d-4 : ℕ) : ℝ) ≤ 6*(d : ℝ) := by exact_mod_cast hpow
  have hpL : Real.log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (p : ℝ))
    linarith
  have hp1L : Real.log ((p : ℝ)-1) ≤ p := by
    have := Real.log_le_sub_one_of_pos hp1
    linarith
  have hdL : Real.log ((d : ℝ)+1) ≤ d := by
    have := Real.log_le_sub_one_of_pos hdp
    linarith
  have h2L : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  simp only [coefficient, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ p)]
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hp1.ne'),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hprod : ((6*d-4 : ℕ) : ℝ) * Real.log ((p : ℝ)-1) ≤ 6*(d : ℝ)*(p : ℝ) := by
    exact (mul_le_mul_of_nonneg_left hp1L (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hpowR (Nat.cast_nonneg p))
  have hpp : 2*(p : ℝ) ≤ 2*(d : ℝ)*(p : ℝ) := by nlinarith
  norm_num
  nlinarith

theorem largeDepthBound (p : ℕ) (hp : 2 ≤ p) (ε C : ℝ)
    (hε : 0 < ε) (hε' : ε < 1/6) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ depth S : ℕ, 0 < S →
      (S : ℝ) ≤ (N : ℝ)^C →
      (let d := max 2 depth
       let t := 6*(Nat.clog 2 S+1)
       N < coefficient p d * t^(6*d-9)) →
      (1/6-ε)*Real.log (N : ℝ)/Real.log (Real.log (N : ℝ)) < (depth : ℝ) := by
  let a : ℝ := 1/6-ε
  let K : ℝ := 6*(C/Real.log 2 + 2)
  let T : ℝ := 500+8*(p : ℝ)+6*K
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 1 ≤ K := by
    dsimp [K]
    have : 0 ≤ C/Real.log 2 := by positivity
    linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hLn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hWn : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hLn
  have hratio : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))/Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hLn
  have hLlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := (tendsto_atTop.1 hLn) 1
  have hWlarge : ∀ᶠ n : ℕ in atTop, max 1 (T/(6*ε)) ≤ Real.log (Real.log (n : ℝ)) :=
    (tendsto_atTop.1 hWn) _
  have hratioSmall : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ))/Real.log (n : ℝ) < a/2 :=
    hratio.eventually (gt_mem_nhds (by positivity))
  have hall : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) ∧
      max 1 (T/(6*ε)) ≤ Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ))/Real.log (n : ℝ) < a/2 :=
    hLlarge.and (hWlarge.and hratioSmall)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hall
  refine ⟨N₀, ?_⟩
  intro N hN depth S hS hsize hfinite
  let L := Real.log (N : ℝ)
  let W := Real.log L
  let d := max 2 depth
  let t := 6*(Nat.clog 2 S+1)
  obtain ⟨hL, hW, hratio'⟩ := hN₀ N hN
  change 1 ≤ L at hL
  change max 1 (T/(6*ε)) ≤ W at hW
  change W/L < a/2 at hratio'
  have hWp : 0 < W := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hW)
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := by
    by_contra! h
    have hz : N = 0 := by exact_mod_cast (show (N : ℝ)=0 by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    subst N
    simp [L] at hL
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) hL
  have hSP : 0 < (S : ℝ) := by exact_mod_cast hS
  have htwo : (2 : ℝ) ≤ a*L/W := by
    apply (le_div_iff₀ hWp).2
    have hh := (div_lt_iff₀ hLp).1 hratio'
    linarith
  by_contra! hdepth
  change (depth : ℝ) ≤ a*L/W at hdepth
  have hd : 2 ≤ d := le_max_left _ _
  have hdR : (d : ℝ) ≤ a*L/W := by
    change ((max 2 depth : ℕ) : ℝ) ≤ _
    push_cast
    exact max_le htwo hdepth
  have htpos : 0 < (t : ℝ) := by dsimp [t]; positivity
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
  have hlogS : Real.logb 2 (S : ℝ) ≤ C*L/Real.log 2 := by
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hh := Real.log_le_log hSP hsize
    rw [Real.log_rpow hNpos] at hh
    exact hh
  have ht : (t : ℝ) ≤ K*L := by
    have hc := Nat.le_pow_clog (by norm_num : 1 < 2) S
    have hclog : (Nat.clog 2 S : ℝ) ≤ Real.logb 2 S + 1 := by
      rcases Nat.lt_or_ge 1 S with h | h
      · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
        have h2 : (((Nat.clog 2 S).pred : ℕ) : ℝ) < Real.logb 2 S := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) hSP, Real.rpow_natCast]
          exact_mod_cast hlt
        have hcpos : 0 < Nat.clog 2 S := Nat.clog_pos (by norm_num) (by omega)
        have heq : Nat.clog 2 S = (Nat.clog 2 S).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
        rw [heq,Nat.cast_add,Nat.cast_one]
        linarith
      · have hz := Nat.clog_of_right_le_one h 2
        interval_cases S <;> simp_all
    dsimp [t,K]
    push_cast
    have hprod : 2 ≤ 2*L := by linarith
    linear_combination (norm := ring_nf) 6*hclog + 6*hlogS + 6*hprod <;> simp
  have hlogt : Real.log (t : ℝ) ≤ K+W := by
    have hh := Real.log_le_log htpos ht
    rw [Real.log_mul (by linarith : K ≠ 0) hLp.ne'] at hh
    have hklog := Real.log_le_sub_one_of_pos (by linarith : 0 < K)
    linarith
  have hlogtn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
  have hApos : 0 < (coefficient p d : ℝ) := by
    unfold coefficient
    have : 0 < p-1 := by omega
    positivity
  have hh := Real.log_lt_log hNpos (show (N : ℝ) < (coefficient p d : ℝ)*(t : ℝ)^(6*d-9) by exact_mod_cast hfinite)
  rw [Real.log_mul hApos.ne' (pow_ne_zero _ htpos.ne'),Real.log_pow] at hh
  have hcoef := coefficientLog hp hd
  have he : ((6*d-9 : ℕ) : ℝ) ≤ 6*(d : ℝ) := by
    exact_mod_cast (show 6*d-9 ≤ 6*d by omega)
  have hprod : ((6*d-9 : ℕ) : ℝ) * Real.log (t : ℝ) ≤
      6*(d : ℝ)*(K+W) :=
    (mul_le_mul_of_nonneg_right he hlogtn).trans
      (mul_le_mul_of_nonneg_left hlogt (by positivity))
  have hupper : L < (d : ℝ)*(T+6*W) := by
    dsimp [T]
    nlinarith
  have hT' : T ≤ 6*ε*W := by
    have := (div_le_iff₀ (by positivity : 0 < 6*ε)).1 ((le_max_right _ _).trans hW)
    linarith
  have hAT : a*T ≤ 6*ε*W :=
    (mul_le_of_le_one_left hT ha1).trans hT'
  have hmass : a*(T+6*W) ≤ W := by
    dsimp [a] at hAT ⊢
    nlinarith
  have hupper' : (d : ℝ)*(T+6*W) ≤ L := by
    calc
      _ ≤ (a*L/W)*(T+6*W) := mul_le_mul_of_nonneg_right hdR (by positivity)
      _ = (a*(T+6*W))*(L/W) := by ring
      _ ≤ W*(L/W) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = L := by field_simp
  linarith

#print axioms ontoRootBound
#print axioms largeDepthBound
#print axioms pow_le_of_le_root

end FregePaperArithmetic

