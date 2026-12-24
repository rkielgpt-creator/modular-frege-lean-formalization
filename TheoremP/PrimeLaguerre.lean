module

public import TheoremP.CitedPlancherel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Fixed-size comparison of the two tilted moments

The finite one-particle recurrence has an order-preserving two-component
form. The second component is also the logarithmic-parameter derivative
of the first, up to a factor of two. This compares nearby parameters
without multiplying separate bounds that each lose a power of the size.
The square-root estimates follow the proof in `CitedPlancherel`.
-/

noncomputable section
open Real
namespace TheoremP.Tilt.Sharp

private def lagState (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k+1 =>
    let u := lagState s k
    let step := u.2 + s^2 * u.1
    (((k:ℝ)+1) * u.1 + step, ((k:ℝ)+1) * step)

private def lagValue (s : ℝ) (k : ℕ) : ℝ := (lagState s k).1
private def lagDiff (s : ℝ) (k : ℕ) : ℝ := (lagState s k).2

private lemma value_zero (s : ℝ) : lagValue s 0 = 1 := rfl
private lemma diff_zero (s : ℝ) : lagDiff s 0 = 0 := rfl

private lemma value_succ (s : ℝ) (k : ℕ) :
    lagValue s (k+1) =
      ((k:ℝ)+1) * lagValue s k + (lagDiff s k + s^2 * lagValue s k) := rfl

private lemma diff_succ (s : ℝ) (k : ℕ) :
    lagDiff s (k+1) = ((k:ℝ)+1) * (lagDiff s k + s^2 * lagValue s k) := rfl

private lemma first_state {R n : ℕ} {q s : ℝ} (hn : n ≤ R)
    (hq : 1 < q) (heq : s^2 = (q-1)^2/q) :
    firstMoment R q n = lagValue s n ∧
      (n:ℝ) * firstMoment R q n - (n:ℝ)^2 * firstMoment R q (n-1) = lagDiff s n := by
  induction n with
  | zero => simp [first_zero R hq, value_zero, diff_zero]
  | succ k ih =>
    obtain ⟨hf, hd⟩ := ih (by omega)
    have hrec := first_recurrence hq (show k ≤ R by omega)
    rw [← heq] at hrec
    have hv : firstMoment R q (k+1) = lagValue s (k+1) := by
      rw [value_succ, ← hf, ← hd]
      linarith only [hrec]
    refine ⟨hv, ?_⟩
    rw [Nat.cast_succ, Nat.add_sub_cancel, hv, hf, value_succ, diff_succ]
    ring

private lemma second_state {R n : ℕ} {q t : ℝ} (hn : n ≤ R)
    (hq : 1 < q) (heq : t^2 = 4*((q-1)^2/q)) :
    secondMoment R q n ≤ (q/(q-1))^2 * lagValue t n ∧
      (n:ℝ) * secondMoment R q n - (n:ℝ)^2 * secondMoment R q (n-1) ≤
        (q/(q-1))^2 * lagDiff t n := by
  induction n with
  | zero => simpa [value_zero, diff_zero] using second_zero R hq
  | succ k ih =>
    obtain ⟨hf, hd⟩ := ih (by omega)
    have hrec := second_recurrence hq (show k ≤ R by omega)
    rw [← heq] at hrec
    have hb : secondMoment R q (k+1) - ((k:ℝ)+1) * secondMoment R q k ≤
        (q/(q-1))^2 * (lagDiff t k + t^2 * lagValue t k) := by
      linarith only [hrec, hd, mul_le_mul_of_nonneg_left hf (sq_nonneg t)]
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    rw [Nat.cast_succ, Nat.add_sub_cancel, value_succ, diff_succ]
    constructor
    · linarith only [hb, mul_le_mul_of_nonneg_left hf hk]
    · linarith only [mul_le_mul_of_nonneg_left hb hk]

private lemma root_step {x : ℝ} (hx : 0 ≤ x) :
    2 * √x * (√(x+1) - √x) ≤ 1 ∧
    1 ≤ 2 * √(x+1) * (√(x+1) - √x) ∧
    √(x+1) * (√(x+1) - √x) ≤ 1 := by
  have hm := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have h0 := Real.sq_sqrt hx
  have h1 := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (√(x+1) - √x)]
  · nlinarith [sq_nonneg (√(x+1) - √x)]
  · nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hm)]

private lemma root_mul {x : ℝ} (hx : 1 ≤ x) {s : ℝ} (hs : s ≤ 1) :
    s * √x ≤ x := by
  refine le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg x) hs) ?_
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- The lower envelope for `D(k)/f(k)` propagates at every step
where its new value is positive. -/
private lemma lower_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : 1 ≤ s * √(x+1)) :
    (s * √(x+1) - 1) * (x+1 + (s * √x - 1 + s^2)) ≤
      (x+1) * (s * √x - 1 + s^2) := by
  have hsx : 0 ≤ s * √(x+1) - s * √x :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs)
  have hdiff : (x+1) * (s * √(x+1) - s * √x) ≤ s * √(x+1) := by
    calc
      _ = (s * √(x+1)) * (√(x+1) * (√(x+1) - √x)) := by
        conv_lhs => lhs; rw [← Real.sq_sqrt (show 0 ≤ x+1 by linarith)]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (root_step hx).2.2
  have hs2 : (s * √(x+1))^2 = (x+1) * s^2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ x+1 by linarith), mul_comm]
  have h1 := mul_nonneg (sub_nonneg.mpr h) hsx
  have h2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - s^2 by nlinarith)
  linarith only [hdiff, hs2, h1, h2]

/-- The upper comparison uses the same inequality in the opposite
direction with the larger envelope `s √k`. -/
private lemma upper_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (x+1) * (s * √x + s^2) ≤ s * √(x+1) * (x+1 + (s * √x + s^2)) := by
  have h1 := sub_nonneg.mpr (root_mul (x := x+1) (by linarith) hs')
  have h2 : 0 ≤ s * √(x+1) - s * √x :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs)
  have hs2 : (s * √(x+1))^2 = (x+1) * s^2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ x+1 by linarith), mul_comm]
  linarith only [mul_nonneg h1 h2, hs2, show 0 ≤ s * √(x+1) * s^2 by positivity]

private lemma envelope {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    0 ≤ lagValue s n ∧ 0 ≤ lagDiff s n ∧
    (s * √(n:ℝ) - 1) * lagValue s n ≤ lagDiff s n ∧
    lagDiff s n ≤ s * √(n:ℝ) * lagValue s n := by
  induction n with
  | zero => norm_num [value_zero, diff_zero]
  | succ k ih =>
    obtain ⟨hf, hd, hlo, hhi⟩ := ih
    have hf' : 0 ≤ lagValue s (k+1) := by rw [value_succ]; positivity
    have hd' : 0 ≤ lagDiff s (k+1) := by rw [diff_succ]; positivity
    have hx : 0 ≤ (k:ℝ) := by positivity
    have hm := root_mul (x := (k:ℝ)+1) (by linarith) hs'
    refine ⟨hf', hd', ?_, ?_⟩
    · rw [Nat.cast_succ]
      by_cases hy : 1 ≤ s * √((k:ℝ)+1)
      · have hgap : 0 ≤ (k:ℝ)+1 - (s * √((k:ℝ)+1) - 1) := by linarith
        rw [value_succ, diff_succ]
        linarith only [mul_le_mul_of_nonneg_left hlo hgap,
          mul_le_mul_of_nonneg_right (lower_step hx hs hs' hy) hf]
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf') hd'
    · rw [Nat.cast_succ, value_succ, diff_succ]
      linarith only [mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hm),
        mul_le_mul_of_nonneg_right (upper_step hx hs hs') hf]

/-- The upper envelope on the scaled difference, in terms of consecutive
values of the original one-particle moment. -/
theorem first_diff {R n : ℕ} {q s : ℝ} (hn : n+1 ≤ R) (hq : 1 < q)
    (hs : 0 < s) (hs' : s ≤ 1) (heq : s^2 = (q-1)^2/q) :
    ((n:ℝ)+1 - s * √((n:ℝ)+1)) * firstMoment R q (n+1) ≤
      ((n:ℝ)+1)^2 * firstMoment R q n := by
  obtain ⟨hf, hd⟩ := first_state hn hq heq
  have h := (envelope hs.le hs' (n+1)).2.2.2
  rw [← hd, ← hf, Nat.cast_succ, Nat.add_sub_cancel] at h
  linarith only [h]

/-- Simultaneous differentiation avoids any closed form or power series. -/
private lemma state_deriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x => lagValue x n) (2 * lagDiff s n / s) s ∧
    HasDerivAt (fun x => lagDiff x n)
      (2 * s * ((n:ℝ) * lagValue s n - lagDiff s n)) s := by
  induction n with
  | zero =>
    constructor
    · simpa [diff_zero, value_zero] using (hasDerivAt_const s (1:ℝ))
    · simpa [diff_zero, value_zero] using (hasDerivAt_const s (0:ℝ))
  | succ k ih =>
    obtain ⟨hf, hd⟩ := ih
    have hi := hasDerivAt_id' s
    have hstep : HasDerivAt (fun x => lagDiff x k + x^2 * lagValue x k)
        (2 * s * (((k:ℝ)+1) * lagValue s k)) s := by
      simp only [sq]
      convert hd.add ((hi.mul hi).mul hf) using 1
      simp only [Pi.mul_apply]
      field_simp
      ring
    constructor
    · simp only [value_succ, diff_succ]
      convert (hf.const_mul ((k:ℝ)+1)).add hstep using 1
      field_simp
    · simp only [value_succ, diff_succ, Nat.cast_succ]
      convert hstep.const_mul ((k:ℝ)+1) using 1
      ring

private def scaled (n : ℕ) (s : ℝ) :=
  s^2 * lagValue s n * exp (-(2 * √(n:ℝ)) * s)

private lemma scaled_deriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (scaled n)
      (2 * s * (lagDiff s n - (s * √(n:ℝ) - 1) * lagValue s n) *
        exp (-(2 * √(n:ℝ)) * s)) s := by
  have hi := hasDerivAt_id' s
  have hf := (state_deriv n hs).1
  have he := (hi.const_mul (-(2 * √(n:ℝ)))).exp
  unfold scaled
  simp only [sq]
  convert ((hi.mul hi).mul hf).mul he using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

private lemma lag_compare (n : ℕ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1) :
    lagValue t n ≤ (s/t)^2 * exp (2 * (t-s) * √(n:ℝ)) * lagValue s n := by
  have hm : MonotoneOn (scaled n) (Set.Icc t s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact (scaled_deriv n (ht.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc t s := interior_subset hx
      exact (scaled_deriv n (ht.trans_le hx'.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc t s := interior_subset hx
      have hx0 := ht.trans_le hx'.1
      have hd := (envelope hx0.le (hx'.2.trans hs) n).2.2.1
      rw [(scaled_deriv n hx0).deriv]
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hd)) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (show 0 < t^2 * exp (-(2 * √(n:ℝ)) * t) by positivity)
  calc
    t^2 * exp (-(2 * √(n:ℝ)) * t) * lagValue t n = scaled n t := by
      unfold scaled
      ring
    _ ≤ scaled n s := hm ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    _ = _ := by
      unfold scaled
      rw [show -(2 * √(n:ℝ)) * s = -(2 * √(n:ℝ)) * t + 2 * (t-s) * √(n:ℝ) by ring,
        Real.exp_add]
      field_simp

/-- Distinct pairs at the half tilt, compared to the first moment at
the full tilt without an additional polynomial loss in the size. -/
theorem second_le_first {R n : ℕ} {q s t : ℝ} (hn : n ≤ R) (hq : 1 < q)
    (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1)
    (hes : s^2 = (q^2-1)^2/q^2) (het : t^2 = 4*((q-1)^2/q)) :
    secondMoment R q n ≤ (q/(q-1))^2 * (s/t)^2 * Real.exp (2 * (t-s) * √(n:ℝ)) *
      firstMoment R (q^2) n := by
  rw [(first_state hn (show 1 < q^2 by nlinarith) hes).1]
  refine (second_state hn hq het).1.trans ?_
  refine (mul_le_mul_of_nonneg_left (lag_compare n ht hts hs) (sq_nonneg (q/(q-1)))).trans ?_
  exact le_of_eq (by ring)

end TheoremP.Tilt.Sharp
