module

public import TheoremP.GradedFactorLower

@[expose] public section

/-!
A necessary scale for this numerical calculation at the child-degree tilt.
It assumes the explicit simpleFactor estimate, a window reaching the full
degree budget and a chosen flatness bound at the child degree.
-/

namespace TheoremP.Graded
open Real

theorem graded_test_cost {n b d R : ℕ} {τ T s : ℝ}
    (hd : 1 ≤ d) (hr : 1 ≤ R) (hb : 16*R^d ≤ b)
    (hT : 2 ≤ T) (hscale : 10/9 * T ≤ √(n:ℝ))
    (ht : 0 < τ) (htd : τ*(R:ℝ)^(d-1) ≤ 1/2) (hs : 0 ≤ s)
    (hf : PrimeTilt.simpleFactor T b s τ < 1) :
    2^18*R^(6*d-4) < n ∧ 2^14*b*R^(5*d-4) < n := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hp := endpoint_factor_lower hT (Nat.cast_nonneg b) hs ht (by positivity) htd hf
  have hs' : T^2 ≤ (n:ℝ) := by
    calc
      _ ≤ (√(n:ℝ))^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := sq_sqrt (by positivity)
  have hm : (32*b*((R:ℝ)^(d-1))^2)^2 < (n:ℝ) :=
    (pow_lt_pow_left₀ hp (by positivity) (by decide : 2 ≠ 0)).trans_le hs'
  have hn : (32*b*(R^(d-1))^2)^2 < n := by exact_mod_cast hm
  constructor
  · calc
      _ = (32*(16*R^d)*(R^(d-1))^2)^2 := by
        rw [show 6*d-4=(d+(d-1)*2)*2 by omega,pow_mul,pow_add,pow_mul]
        ring
      _ ≤ (32*b*(R^(d-1))^2)^2 := by gcongr
      _ < n := hn
  · calc
      _ = 1024*b*(16*R^d)*(R^(d-1))^4 := by
        rw [show 5*d-4=d+(d-1)*4 by omega,pow_add,pow_mul]
        ring
      _ ≤ 1024*b*b*(R^(d-1))^4 := by gcongr
      _ = (32*b*(R^(d-1))^2)^2 := by ring
      _ < n := hn

end TheoremP.Graded
