module

public import TheoremP.GradedScale
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
Invert the finite one-surplus estimate at an arbitrary board size.
A uniform bound loses just a factor of two in the base to absorb (d+1)².
All logarithms of real numbers are natural.
-/

noncomputable section
namespace TheoremP.Graded
open ModFrege Real

variable {p N d S : ℕ}

private lemma rate_log (p S : ℕ) (hS : 1 ≤ S) :
    ((rate p (6*(Nat.log 2 S+1+1)) : ℕ) : ℝ) ≤ 12*(p:ℝ)*(1+log S) := by
  let r := Nat.log 2 S
  have hr : 2^r ≤ S := Nat.pow_log_le_self 2 (by omega)
  have half : 1/2 ≤ log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have hlog : (r:ℝ)*log 2 ≤ log S := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hr)
  have hu : 6*((r:ℝ)+1+1) ≤ 12*(1+log S) := by
    linarith only [mul_le_mul_of_nonneg_left half (show 0 ≤ (r:ℝ) by positivity), hlog]
  have hlo : ((p-1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.sub_le p 1)
  unfold rate
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]
  norm_num
  calc
    _ ≤ 6*((r:ℝ)+1+1)*p := mul_le_mul_of_nonneg_left hlo (by positivity)
    _ ≤ 12*(1+log S)*p := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

/-- Inversion before absorbing the polynomial factor in the depth. -/
theorem graded_log (hS : 1 ≤ S)
    (h : ∀ r : ℕ, 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) ≤ N → 2^r < S) :
    (N:ℝ) < 2^89*((d:ℝ)+1)^2*(p:ℝ)^2*(12*(p:ℝ)*(1+log S))^(6*d-4) := by
  let r := Nat.log 2 S + 1
  have htop : S < 2^r := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  have hcost : N < 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) := by
    apply Nat.lt_of_not_ge
    intro hc
    exact (not_lt_of_ge htop.le) (h r hc)
  have hreal : (N:ℝ) < 2^89*((d:ℝ)+1)^2*(p:ℝ)^2*
      ((rate p (6*(r+1)) : ℕ) : ℝ)^(6*d-4) := by exact_mod_cast hcost
  exact hreal.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rate_log p S hS) _) (by positivity))

/-- The depth-dependent prefactor is absorbed inside the power. -/
theorem graded_uniform (hd : 1 ≤ d) (hS : 1 ≤ S)
    (h : ∀ r : ℕ, 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) ≤ N → 2^r < S) :
    (N:ℝ) ≤ 2^89*(p:ℝ)^2*(24*(p:ℝ)*(1+log S))^(6*d-4) := by
  have hs := Real.log_nonneg (show (1:ℝ) ≤ S by exact_mod_cast hS)
  have h2 : ((d:ℝ)+1)^2 ≤ 2^(6*d-4) := by
    have h1 : (d:ℝ)+1 ≤ 2^d := by
      exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_pow_self (by decide : 1 < 2))
    calc
      _ ≤ ((2:ℝ)^d)^2 := pow_le_pow_left₀ (by positivity) h1 _
      _ = 2^(d*2) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (graded_log hS h).le.trans ?_
  calc
    _ ≤ 2^89*(2:ℝ)^(6*d-4)*(p:ℝ)^2*(12*(p:ℝ)*(1+log S))^(6*d-4) := by gcongr
    _ = _ := by
      rw [show 24*(p:ℝ)*(1+log S) = 2*(12*(p:ℝ)*(1+log S)) by ring, mul_pow (2:ℝ)]
      ring

variable [Fact p.Prime]

/-- A uniform exponential lower bound on the size. -/
theorem graded_size (hd : 1 ≤ d) (hS : 1 ≤ S) (hN : 2 ≤ N)
    (h : ∀ r : ℕ, 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) ≤ N → 2^r < S) :
    exp (((N:ℝ)/(2^89*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹) /
      (24*(p:ℝ)) - 1) ≤ (S:ℝ) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hs0 : 0 < (S:ℝ) := by linarith
  have hlog := Real.log_nonneg hs
  have hdiv : (N:ℝ)/(2^89*(p:ℝ)^2) ≤ (24*(p:ℝ)*(1+log S))^(6*d-4) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact graded_uniform hd hS h
  have hroot := Real.rpow_le_rpow (by positivity) hdiv
    (by positivity : (0:ℝ) ≤ ((6*d-4 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hroot
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log hs0)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  exact hroot.trans_eq (by ring)

/-- A uniform depth lower bound for polynomial size, retaining the minus
four in the power of the degree scale. -/
theorem graded_depth (hd : 1 ≤ d) (hS : 1 ≤ S) (hN : 2 ≤ N)
    (h : ∀ r : ℕ, 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) ≤ N → 2^r < S)
    (k : ℕ) (hk : S ≤ N^k) :
    (4 + (log (N:ℝ) - log (2^89*(p:ℝ)^2)) /
      log (24*(p:ℝ)*(1+(k:ℝ)*log (N:ℝ)))) / 6 ≤ (d:ℝ) := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hs₀ : 0 < (S:ℝ) := by linarith
  have hlog := Real.log_nonneg hs
  have hNlog := Real.log_nonneg (show 1 ≤ (N:ℝ) by linarith)
  have hsk : log S ≤ (k:ℝ)*log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log hs₀ (by exact_mod_cast hk)
  let A := 24*(p:ℝ)*(1+(k:ℝ)*log N)
  have ha : 1 < A := by
    unfold A
    linarith only [hp, show 0 ≤ (p:ℝ)*k*log N by positivity]
  have ha₀ : 0 < A := by linarith
  have hsA : 24*(p:ℝ)*(1+log S) ≤ A :=
    mul_le_mul_of_nonneg_left (by linarith only [hsk]) (by positivity)
  have hbound : (N:ℝ) ≤ 2^89*(p:ℝ)^2*A^(6*d-4) :=
    (graded_uniform hd hS h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsA _) (by positivity))
  have hln := Real.log_le_log hn₀ hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 4 ≤ 6*d), Nat.cast_mul] at hln
  simp only [Nat.cast_ofNat] at hln
  change (4 + (log (N:ℝ) - log (2^89*(p:ℝ)^2)) / log A) / 6 ≤ (d:ℝ)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<6), add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (Real.log_pos ha)]
  linarith only [hln]

end TheoremP.Graded
