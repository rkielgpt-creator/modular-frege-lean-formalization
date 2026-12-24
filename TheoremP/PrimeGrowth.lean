module

public import TheoremP.PrimeShift

@[expose] public section

/-!
# Comparing ordinary moments on the two board sizes
-/

noncomputable section
open Real
namespace TheoremP.Tilt.Prime

variable {R n k B : ℕ} {q s T τ : ℝ}

private lemma growth_scalar {x F G : ℝ} (hT : 2 ≤ T) (hx : 0 < x)
    (hroot : T ≤ √x) (hs : 0 < s) (hs' : s ≤ 1) (hG : 0 ≤ G)
    (hd : (x - s * √x) * G ≤ x^2 * F) :
    G ≤ x * exp (2/T) * F := by
  have hT0 : 0 < T := by linarith
  have hbase : T * (s * √x) ≤ x := by
    calc
      _ ≤ √x * √x := mul_le_mul hroot (mul_le_of_le_one_left (by positivity) hs')
        (by positivity) (by positivity)
      _ = x := Real.mul_self_sqrt hx.le
  have hhalf : 2 * (s * √x) ≤ x :=
    (mul_le_mul_of_nonneg_right hT (by positivity)).trans hbase
  have hinc : s * √x ≤ (2/T) * (x - s * √x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
    linarith only [hbase, hhalf]
  have hco : x ≤ exp (2/T) * (x - s * √x) := by
    have hn : 0 ≤ x - s * √x := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hn)
    linarith only [hinc]
  apply le_of_mul_le_mul_left _ hx
  calc
    _ ≤ exp (2/T) * (x - s * √x) * G := mul_le_mul_of_nonneg_right hco hG
    _ = exp (2/T) * ((x - s * √x) * G) := by ring
    _ ≤ exp (2/T) * (x^2 * F) := mul_le_mul_of_nonneg_left hd (exp_pos _).le
    _ = _ := by ring

private lemma step_factor (hT : 0 < T) (hτ : 0 < τ) (hn : τ*T ≤ (n:ℝ))
    (hk : k < B) :
    (((n+k : ℕ):ℝ)+1) * exp (2/T) ≤
      (n:ℝ) * exp ((B:ℝ)/(τ*T) + 2/T) := by
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  rw [Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hle : ((k:ℝ)+1) ≤ B := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hdiv : (B:ℝ) / n ≤ (B:ℝ) / (τ*T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn0.le)
  rw [Nat.cast_add]
  have hh := mul_le_mul_of_nonneg_left hdiv hn0.le
  rw [show (n:ℝ)*((B:ℝ)/n) = B by field_simp] at hh
  linarith only [hle, hh]

theorem first_growth (hnR : n+B ≤ R) (hT : 2 ≤ T)
    (hroot : T ≤ √(n:ℝ)) (hn : τ*T ≤ (n:ℝ))
    (hτ : 0 < τ) (hq : 1 < q) (hs : 0 < s) (hs' : s ≤ 1) (heq : s^2 = (q-1)^2/q) :
    firstMoment R q (n+B) ≤ (√(n:ℝ)^B)^2 *
      exp ((B:ℝ)^2/(τ*T) + 2*B/T) * firstMoment R q n := by
  have hT0 : 0 < T := by linarith
  let A := (n:ℝ) * exp ((B:ℝ)/(τ*T) + 2/T)
  have hA : 0 ≤ A := by unfold A; positivity
  have aux (k : ℕ) (hk : k ≤ B) :
      firstMoment R q (n+k) ≤ A^k * firstMoment R q n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := Sharp.first_diff (show n+k+1 ≤ R by omega) hq hs hs' heq
      have hr : T ≤ √(((n+k : ℕ):ℝ)+1) := by
        refine hroot.trans (Real.sqrt_le_sqrt ?_)
        rw [Nat.cast_add]
        linarith [show 0 ≤ (k:ℝ) by positivity]
      have hg := growth_scalar hT (by positivity) hr hs hs'
        (first_nonneg _ _ hq) hd
      refine hg.trans ?_
      rw [pow_succ' A k, mul_assoc A (A^k)]
      exact mul_le_mul (step_factor hT0 hτ hn hk) (ih (by omega))
        (first_nonneg _ _ hq) hA
  refine le_trans (aux B le_rfl) ?_
  unfold A
  rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul (√(n:ℝ)) B 2, Nat.mul_comm B 2, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))]
  have he : (B:ℝ) * ((B:ℝ)/(τ*T) + 2/T) = (B:ℝ)^2/(τ*T) + 2*B/T := by ring
  rw [he]

end TheoremP.Tilt.Prime
