module

public import TheoremP.PhpSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The `(N log N)^{1/(6d−8)}` form of the written-script bound

`NetBound.md` deduces by hand, from `functional_explicit`, that written scripts refuting
functional pigeonhole have size `2^{Ω((N log N)^{1/(6d−8)})}`.  This file is that step in Lean,
with explicit constants and no "for large `N`".

Notation: `C = tileScale p d`, `A = boardScale p d`, `k = ⌈B/C⌉` (the copy count),
`M = limitConst p d B = (log (k·2^73·A) + (6d−8)) · k·2^73·A`, `S` the size of the script.

* `php_size_poly`: `N · log N < M · (6·(log₂ S + 2))^(6d−8)`.
* `php_size_limit`: `(N · log N / M)^{1/(6d−8)} / 6 − 2 < log₂ S`.

So `log₂ S ≥ c·(N log N)^{1/(6d−8)} − 2` with `c = M^{−1/(6d−8)}/6`, which for `B ≤ C` depends
only on `p` and `d`.  Scope as in `PhpSize.lean`: written `ModTree` scripts, subfamilies of
`FPHPT`; no onto clauses.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.NetData
open ModFrege Light
variable {p d B N : ℕ} [Fact p.Prime]
set_option exponentiation.threshold 512

lemma boardScale_pos (p d : ℕ) [Fact p.Prime] : 0 < boardScale p d := by
  have hp : 0 < p-1 := primePred p
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have hC := tileScale_pos p d
  unfold boardScale
  positivity

/-- `k·2^73·A` with `k = ⌈B/C⌉`. -/
def limitScale (p d B : ℕ) : ℝ :=
  (⌈(B:ℝ)/(tileScale p d : ℝ)⌉₊ : ℝ) * (2^73 * (boardScale p d : ℝ))

/-- The constant of the limit form. -/
def limitConst (p d B : ℕ) : ℝ :=
  (Real.log (limitScale p d B) + ((6*d-8 : ℕ) : ℝ)) * limitScale p d B

lemma limitScale_ge (p d : ℕ) [Fact p.Prime] {B : ℕ} (hB : 1 ≤ B) :
    (2:ℝ) ≤ limitScale p d B := by
  have hk : (1:ℝ) ≤ (⌈(B:ℝ)/(tileScale p d : ℝ)⌉₊ : ℝ) := by
    have hC : (0:ℝ) < (tileScale p d : ℝ) := by exact_mod_cast tileScale_pos p d
    have hBr : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hBr hC)
  have hA : (1:ℝ) ≤ (boardScale p d : ℝ) := by exact_mod_cast boardScale_pos p d
  unfold limitScale
  nlinarith

/-- The real-number core: `N·log (2t) < K·t^α` with `t ≥ 6`, `K ≥ 2`, `α ≥ 1` gives
`N·log N < (log K + α)·K·t^α`. -/
lemma log_absorb {N K t : ℝ} {α : ℕ} (hN : 0 ≤ N) (hK : 2 ≤ K) (ht : 6 ≤ t)
    (hL : 1 ≤ Real.log (2*t)) (h : N * Real.log (2*t) < K * t^α) :
    N * Real.log N < (Real.log K + α) * K * t^α := by
  have ht0 : (0:ℝ) < t := by linarith
  have hK0 : (0:ℝ) < K := by linarith
  have hpow : (0:ℝ) < t^α := pow_pos ht0 α
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlogt : Real.log t ≤ Real.log (2*t) := Real.log_le_log ht0 (by linarith)
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hc : 0 < Real.log K + α := by
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · subst h0
      have : 0 < Real.log K := Real.log_pos (by linarith)
      simpa using this
    · have : (0:ℝ) < α := by exact_mod_cast h0
      linarith
  rcases eq_or_lt_of_le hN with h0 | hpos
  · rw [← h0]; simp only [zero_mul]; positivity
  -- log N ≤ (log K + α)·log (2t)
  have hNlt : N < K * t^α := lt_of_le_of_lt (le_mul_of_one_le_right hN hL) h
  have hlogN : Real.log N ≤ (Real.log K + α) * Real.log (2*t) := by
    have h1 : Real.log N < Real.log (K * t^α) := Real.log_lt_log hpos hNlt
    rw [Real.log_mul hK0.ne' hpow.ne', Real.log_pow] at h1
    have h2 : (α:ℝ) * Real.log t ≤ α * Real.log (2*t) :=
      mul_le_mul_of_nonneg_left hlogt (Nat.cast_nonneg _)
    have h3 : Real.log K ≤ Real.log K * Real.log (2*t) := le_mul_of_one_le_right hlogK hL
    linarith
  calc N * Real.log N ≤ N * ((Real.log K + α) * Real.log (2*t)) :=
        mul_le_mul_of_nonneg_left hlogN hN
    _ = (Real.log K + α) * (N * Real.log (2*t)) := by ring
    _ < (Real.log K + α) * (K * t^α) := mul_lt_mul_of_pos_left h hc
    _ = (Real.log K + α) * K * t^α := by ring

/-- `⌈log₂ S⌉ ≤ log₂ S + 1`. -/
lemma clog_le_logb (S : ℕ) : (Nat.clog 2 S : ℝ) ≤ Real.logb 2 S + 1 := by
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

/-- **The polynomial form with the logarithm.**
`N · log N < M · (6·(log₂ S + 2))^(6d−8)`. -/
theorem php_size_poly (hpos : 1 ≤ B) (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    (N:ℝ) * Real.log N <
      limitConst p d B * (6*(Real.logb 2 (ModTree.size l) + 2))^(6*d-8) := by
  have h0 := php_size_log hpos hd hF ref limit
  set r := Nat.clog 2 (ModTree.size l) with hr
  unfold scriptThreshold at h0
  simp only [] at h0
  set t := 6*(r+1) with ht
  have ht6 : 6 ≤ t := by omega
  have htR : (6:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht6
  have hL := log_large ht6
  have hC := tileScale_pos p d
  have hCr : (0:ℝ) < (tileScale p d : ℝ) := by exact_mod_cast hC
  have hA : (1:ℝ) ≤ (boardScale p d : ℝ) := by exact_mod_cast boardScale_pos p d
  set k := ⌈(B:ℝ)/(tileScale p d : ℝ)⌉₊ with hk
  set X : ℝ := (2:ℝ)^65 * (boardScale p d : ℝ) * (t:ℝ)^(6*d-8) with hX
  set Lg : ℝ := Real.log (2*(t:ℝ)) with hLg
  -- the copy count is at most k
  have hk' : ⌈(B:ℝ)/(↑(tileScale p d * t^(d-1) : ℕ) : ℝ)⌉₊ ≤ k := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCr
    exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have h1 : N < k * (128 * ⌈X / Lg⌉₊) := lt_of_lt_of_le h0 (Nat.mul_le_mul_right _ hk')
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by
    have hBr : (0:ℝ) < (B:ℝ) := by exact_mod_cast hpos
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hBr hCr)
  -- X / log ≥ 1
  have hpow : (t:ℝ) ≤ (t:ℝ)^(6*d-8) := le_self_pow₀ (by linarith) (by omega)
  have hXt : 2*(t:ℝ) ≤ X := by
    have h2 : (2:ℝ) ≤ (2:ℝ)^65 * (boardScale p d : ℝ) := by nlinarith
    calc 2*(t:ℝ) ≤ ((2:ℝ)^65 * (boardScale p d : ℝ)) * (t:ℝ)^(6*d-8) :=
          mul_le_mul h2 hpow (by linarith) (by positivity)
      _ = X := rfl
  have hLgle : Lg ≤ 2*(t:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*(t:ℝ) by linarith)
    linarith
  have hLg0 : 0 < Lg := by linarith
  have hY1 : 1 ≤ X / Lg := by
    rw [le_div_iff₀ hLg0]; linarith
  have hceil : ((⌈X / Lg⌉₊ : ℕ) : ℝ) ≤ 2 * (X / Lg) := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ X / Lg)).le
    linarith
  have h2 : (N:ℝ) < (k:ℝ) * (128 * (2 * (X / Lg))) := by
    have : (N:ℝ) < ((k * (128 * ⌈X / Lg⌉₊) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    calc (N:ℝ) < (k:ℝ) * (128 * (⌈X / Lg⌉₊ : ℝ)) := this
      _ ≤ (k:ℝ) * (128 * (2 * (X / Lg))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
  have h3 : (N:ℝ) * Lg < limitScale p d B * (t:ℝ)^(6*d-8) := by
    have e : (k:ℝ) * (128 * (2 * (X / Lg))) = (limitScale p d B * (t:ℝ)^(6*d-8)) / Lg := by
      rw [hX]; unfold limitScale; rw [← hk]; ring
    rw [e, lt_div_iff₀ hLg0] at h2
    exact h2
  have h4 := log_absorb (Nat.cast_nonneg N) (limitScale_ge p d hpos) htR hL h3
  -- t ≤ 6·(log₂ S + 2)
  have hty : (t:ℝ) ≤ 6*(Real.logb 2 (ModTree.size l) + 2) := by
    have := clog_le_logb (ModTree.size l)
    rw [← hr] at this
    rw [ht]; push_cast; linarith
  have hc0 : 0 ≤ limitConst p d B := by
    unfold limitConst
    have hS := limitScale_ge p d hpos
    have : 0 ≤ Real.log (limitScale p d B) := Real.log_nonneg (by linarith)
    have : (0:ℝ) ≤ ((6*d-8 : ℕ) : ℝ) := Nat.cast_nonneg _
    apply mul_nonneg <;> linarith
  calc (N:ℝ) * Real.log N < limitConst p d B * (t:ℝ)^(6*d-8) := by
        unfold limitConst; exact h4
    _ ≤ limitConst p d B * (6*(Real.logb 2 (ModTree.size l) + 2))^(6*d-8) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hty _) hc0

/-- **The limit form.**  For every written script of depth at most `d ≥ 2` and size `S`
refuting a subfamily of functional pigeonhole with `N + B` pigeons and `N` holes,
`(N · log N / M)^{1/(6d−8)} / 6 − 2 < log₂ S`, `M = limitConst p d B`. -/
theorem php_size_limit (hpos : 1 ≤ B) (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) * Real.log N / limitConst p d B)^((((6*d-8 : ℕ) : ℝ))⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) := by
  have h := php_size_poly hpos hd hF ref limit
  set y : ℝ := 6*(Real.logb 2 (ModTree.size l) + 2) with hy
  have hα : (6*d-8 : ℕ) ≠ 0 := by omega
  have hM : 0 < limitConst p d B := by
    unfold limitConst
    have hS := limitScale_ge p d hpos
    have h1 : 0 ≤ Real.log (limitScale p d B) := Real.log_nonneg (by linarith)
    have h2 : (0:ℝ) < ((6*d-8 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hα
    apply mul_pos <;> linarith
  have hy0 : 0 ≤ y := by
    have hS0 : 0 ≤ Real.logb 2 (ModTree.size l) := by
      rcases Nat.eq_zero_or_pos (ModTree.size l) with h0 | h0
      · rw [h0]; simp
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h0)
    rw [hy]; linarith
  have hx0 : 0 ≤ (N:ℝ) * Real.log N / limitConst p d B := by
    apply div_nonneg _ hM.le
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast h0))
  have hlt : (N:ℝ) * Real.log N / limitConst p d B < y^(6*d-8) := by
    rw [div_lt_iff₀ hM, mul_comm (y^(6*d-8))]; exact h
  have hroot := Real.rpow_lt_rpow hx0 hlt
    (show (0:ℝ) < (((6*d-8 : ℕ) : ℝ))⁻¹ by
      exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hα))
  rw [Real.pow_rpow_inv_natCast hy0 hα] at hroot
  rw [hy] at hroot
  linarith

end TheoremP.Mobius.NetData
