module

public import FregePaperArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Filter Real
open scoped Topology
noncomputable section
namespace FregePaperArithmetic
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem clogUpper (S : ℕ) : (Nat.clog 2 S : ℝ) ≤ Real.logb 2 S + 1 := by
  rcases Nat.lt_or_ge 1 S with h | h
  · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hS : (0:ℝ) < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
    have h1 : ((2:ℝ)^((Nat.clog 2 S).pred)) < (S:ℝ) := by exact_mod_cast hlt
    have h2 : (((Nat.clog 2 S).pred : ℕ) : ℝ) < Real.logb 2 S := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hS, Real.rpow_natCast]
      exact h1
    have hc : 0 < Nat.clog 2 S := Nat.clog_pos (by norm_num) (by omega)
    have h3 : ((Nat.clog 2 S : ℕ) : ℝ) = (((Nat.clog 2 S).pred : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 S = (Nat.clog 2 S).pred + 1 := by
        rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    linarith
  · have h0 : Nat.clog 2 S = 0 := Nat.clog_of_right_le_one h 2
    have hl : Real.logb 2 S = 0 := by
      interval_cases S <;> simp
    rw [h0, hl]; norm_num

theorem surplusMinLog (A U B N S e f : ℕ)
    (ha : 0<A) (hu : 0<U) (hb : 2≤B) (he : 0<e) (hf : 0<f)
    (hfinite : N < A*(6*(Nat.clog 2 S+1))^e +
      (B-1)*(U*(6*(Nat.clog 2 S+1))^f)) :
    min (((N:ℝ)/(2*A))^((e:ℝ)⁻¹))
      (((N:ℝ)/(2*U*((B-1:ℕ):ℝ)))^((f:ℝ)⁻¹))/6-2 < Real.logb 2 S := by
  let t : ℕ := 6*(Nat.clog 2 S+1)
  let X := ((N:ℝ)/(2*A))^((e:ℝ)⁻¹)
  let Y := ((N:ℝ)/(2*U*((B-1:ℕ):ℝ)))^((f:ℝ)⁻¹)
  have hA : 0 < (2*(A:ℝ)) := by positivity
  have hB : 0 < (2*(U:ℝ)*((B-1:ℕ):ℝ)) := by
    have : 0<B-1 := by omega
    positivity
  have hmin : min X Y<(t:ℝ) := by
    by_contra! h
    have hx : (t:ℝ)≤X := h.trans (min_le_left _ _)
    have hy : (t:ℝ)≤Y := h.trans (min_le_right _ _)
    have h1 := pow_le_of_le_root (Nat.cast_nonneg t) (div_nonneg (Nat.cast_nonneg N) hA.le) he hx
    have h2 := pow_le_of_le_root (Nat.cast_nonneg t) (div_nonneg (Nat.cast_nonneg N) hB.le) hf hy
    have h1' := (le_div_iff₀ hA).1 h1
    have h2' := (le_div_iff₀ hB).1 h2
    have hR : (N:ℝ)<(A:ℝ)*(t:ℝ)^e+((B-1:ℕ):ℝ)*(U*(t:ℝ)^f) := by exact_mod_cast hfinite
    nlinarith
  have ht : (t:ℝ)≤6*(Real.logb 2 S+2) := by
    dsimp [t]
    push_cast
    linarith [clogUpper S]
  change min X Y/6-2 < Real.logb 2 S
  linarith

/-- With a polynomial written-size cap N^C, the logarithmic parameter
t is bounded above by a fixed multiple of log N for log N≥1. -/
theorem tUnderPolynomialCap (N S : ℕ) (hS : 0<S) (hN : 0<N) (C : ℝ)
    (hC : 0<C) (hL : 1≤log (N:ℝ)) (hsize : (S:ℝ)≤(N:ℝ)^C) :
    (6*(Nat.clog 2 S+1):ℕ) ≤ 6*(C/log 2+2)*log (N:ℝ) := by
  have hlog2 : 0<log 2 := log_pos (by norm_num)
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hSR : 0<(S:ℝ) := by exact_mod_cast hS
  have hs : logb 2 (S:ℝ) ≤ C*log (N:ℝ)/log 2 := by
    unfold logb
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hh := log_le_log hSR hsize
    rw [log_rpow hNR] at hh
    exact hh
  have h := clogUpper S
  push_cast
  have h2 : 2≤2*log (N:ℝ) := by linarith
  linear_combination (norm := ring_nf) 6*h+6*hs+6*h2 <;> simp

theorem surplusSuperpolyArithmetic (A U e f : ℕ) (ha : 0<A) (hu : 0<U)
    (he : 0<e) (hf : 0<f) (B : ℕ→ℕ) (C : ℝ) (hC : 0<C)
    (hB : Tendsto (fun N : ℕ => (B N:ℝ)*log (N:ℝ)^f/(N:ℝ)) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ∀ S : ℕ, 0<S →
      (N < A*(6*(Nat.clog 2 S+1))^e +
        (B N-1)*(U*(6*(Nat.clog 2 S+1))^f)) →
      (N:ℝ)^C < (S:ℝ) := by
  let K := 6*(C/log 2+2)
  have hk : 0<K := by
    dsimp [K]
    have : 0<log 2 := log_pos (by norm_num)
    positivity
  have hLog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => log (N:ℝ)^e/(N:ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 e one_ne_zero
    simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  have hlim := (h1.const_mul ((A:ℝ)*K^e)).add (hB.const_mul ((U:ℝ)*K^f))
  have hlim' : Tendsto (fun N:ℕ=> (A:ℝ)*K^e*(log (N:ℝ)^e/(N:ℝ))+
      (U:ℝ)*K^f*((B N:ℝ)*log (N:ℝ)^f/(N:ℝ))) atTop (𝓝 0) := by simpa using hlim
  have hevent := hlim'.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hlogevent : ∀ᶠ N:ℕ in atTop, 1≤log (N:ℝ) := (tendsto_atTop.1 hLog) 1
  have hnpos : ∀ᶠ N:ℕ in atTop, 0<N := eventually_gt_atTop 0
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hevent.and (hlogevent.and hnpos))
  refine ⟨N₀,?_⟩
  intro N hN S hS hfinite
  obtain ⟨hsmall,hlog,hn⟩ := hN₀ N hN
  by_contra! hs
  let t : ℕ := 6*(Nat.clog 2 S+1)
  have ht : (t:ℝ)≤K*log (N:ℝ) := tUnderPolynomialCap N S hS hn C hC hlog hs
  have ht₀ : 0≤(t:ℝ) := Nat.cast_nonneg _
  have hPow1 := pow_le_pow_left₀ ht₀ ht e
  have hPow2 := pow_le_pow_left₀ ht₀ ht f
  have hBR : ((B N-1:ℕ):ℝ)≤(B N:ℝ) := by exact_mod_cast Nat.sub_le (B N) 1
  have h1 : (A:ℝ)*(t:ℝ)^e≤(A:ℝ)*K^e*(log (N:ℝ))^e := by
    rw [mul_pow] at hPow1
    exact (mul_le_mul_of_nonneg_left hPow1 (Nat.cast_nonneg A)).trans_eq (by ring)
  have h2 : ((B N-1:ℕ):ℝ)*(U*(t:ℝ)^f)≤(B N:ℝ)*U*K^f*(log (N:ℝ))^f := by
    rw [mul_pow] at hPow2
    calc
      _ ≤ (B N:ℝ)*(U*(t:ℝ)^f) := mul_le_mul_of_nonneg_right hBR (by positivity)
      _ ≤ (B N:ℝ)*(U*(K^f*(log (N:ℝ))^f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow2 (Nat.cast_nonneg U)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hNreal : 0<(N:ℝ) := by exact_mod_cast hn
  have hsum : (A:ℝ)*K^e*(log (N:ℝ))^e+
      (B N:ℝ)*U*K^f*(log (N:ℝ))^f < N := by
    apply (div_lt_one hNreal).1
    have hEq : ((A:ℝ)*K^e*(log (N:ℝ))^e+(B N:ℝ)*U*K^f*(log (N:ℝ))^f)/(N:ℝ) =
        (A:ℝ)*K^e*(log (N:ℝ)^e/(N:ℝ))+(U:ℝ)*K^f*((B N:ℝ)*log (N:ℝ)^f/(N:ℝ)) := by ring
    rw [hEq]
    exact hsmall
  have hfinite' : (N:ℝ)<(A:ℝ)*(t:ℝ)^e+((B N-1:ℕ):ℝ)*(U*(t:ℝ)^f) := by exact_mod_cast hfinite
  linarith

#print axioms surplusMinLog
#print axioms tUnderPolynomialCap
#print axioms surplusSuperpolyArithmetic
end FregePaperArithmetic

