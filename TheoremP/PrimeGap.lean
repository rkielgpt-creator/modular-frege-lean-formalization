module

public import TheoremP.PrimeLaguerre

@[expose] public section

/-!
# A finite cubic gap for `0 < τ ≤ 1/5`

Use the upper part of the allowed size window. The factor `10/9` in the
size bound compensates exactly for bounding `exp (τ/2)` by `10/9` in
the factorization of the difference of the two recurrence parameters.
-/

noncomputable section
open Real
namespace TheoremP.Tilt.Sharp

private lemma log_scale {τ T : ℝ} (hT : 2 ≤ T) (hτ' : τ ≤ 1/5)
    (hlog : 20*Real.log T ≤ T*τ^3) : 1 ≤ T * τ^2 := by
  have hT0 : 0 < T := by linarith
  have hinv : T⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT0 (by norm_num)]
    linarith
  have h₁ : 1 ≤ T * τ^3 := by
    linarith only [Real.one_sub_inv_le_log_of_pos hT0, hinv, hlog]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hT0.le)
  linarith only [mul_le_mul_of_nonneg_left (show τ ≤ 1 by linarith) (sq_nonneg τ)]

private lemma prefactor {q τ T : ℝ} (hτ : 0 < τ)
    (hscale : 1 ≤ T*τ^2) (hq : τ / 2 ≤ q-1) (hq' : q ≤ 10/9) :
    (q/(q-1))^2 ≤ 9*T := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hp : q / (q-1) ≤ 3 / τ := by
    rw [div_le_div_iff₀ hq1 hτ]
    linarith only [mul_le_mul_of_nonneg_right hq' hτ.le, hq, hτ]
  refine (pow_le_pow_left₀ (div_nonneg hq0.le hq1.le) hp 2).trans ?_
  rw [div_pow, div_le_iff₀ (show 0 < τ^2 by positivity)]
  linarith only [hscale]

private lemma first_nonneg {q : ℝ} (hq : 1 < q) (R m : ℕ) : 0 ≤ firstMoment R q m := by
  unfold firstMoment moment
  refine mul_nonneg (div_nonneg (by linarith) (by linarith)) (Finset.sum_nonneg ?_)
  intro c _
  exact mul_nonneg (sq_nonneg _) (one_pos hq _ _).le

/-- One choice of recurrence parameters controls the entire interval of
sizes above `n`. In particular it works at both `n` and `n+B`. -/
theorem parameters {τ T : ℝ} {n : ℕ} (hT : 2 ≤ T) (hτ : 0 < τ) (hτ' : τ ≤ 1/5)
    (hscale : 10/9*T ≤ √(n:ℝ)) (hlog : 20*Real.log T ≤ T*τ^3) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s = (exp (τ/2)^2 - 1) / exp (τ/2) ∧
      τ*T ≤ s*√(n:ℝ) ∧ ∀ (R m : ℕ), n ≤ m → m ≤ R →
        secondMoment R (exp (τ/2)) m ≤
          36*T * exp (-(T*τ^3)/16) * firstMoment R (exp τ) m := by
  let q := exp (τ / 2)
  let r := exp (τ / 4)
  have hT0 : 0 < T := by linarith
  have hq : τ / 2 ≤ q - 1 := by
    unfold q
    linarith only [Real.add_one_le_exp (τ / 2)]
  have hr : τ / 4 ≤ r - 1 := by
    unfold r
    linarith only [Real.add_one_le_exp (τ / 4)]
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hq2 : q ≤ 10/9 := by
    refine (Real.exp_bound_div_one_sub_of_interval
      (x := τ / 2) (by positivity) (by linarith)).trans ?_
    exact (div_le_iff₀ (by linarith : 0 < 1 - τ/2)).mpr (by linarith)
  have hrq : r^2 = q := by
    unfold r q
    rw [sq, ← Real.exp_add, show τ / 4 + τ / 4 = τ / 2 by ring]
  let s := (q^2 - 1) / q
  let t := 2 * (q-1) / r
  have hs : 9/10 * τ ≤ s := by
    unfold s
    rw [le_div_iff₀ hq0]
    refine le_trans (mul_le_mul_of_nonneg_left hq2 (by positivity)) ?_
    linarith only [hq, sq_nonneg (q-1)]
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by
    unfold s
    rw [div_le_iff₀ hq0]
    linarith only [mul_le_mul_of_nonneg_right hq2 hq0.le, hq2]
  have ht : 0 < t := div_pos (by linarith) hr0
  have hgap : 9/10 * τ^3 / 32 ≤ s-t := by
    calc
      _ ≤ (q-1) * (r-1)^2 / q := by
        rw [le_div_iff₀ hq0]
        calc
          _ ≤ 9/10 * τ^3 / 32 * (10/9) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
          _ = τ / 2 * (τ / 4)^2 := by ring
          _ ≤ _ := mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2)
            (by positivity) (by linarith)
      _ = s - t := by
        unfold s t
        rw [← hrq]
        field_simp
        ring
  have hts : t ≤ s := by linarith only [hgap, show 0 ≤ τ^3 by positivity]
  have hratio : s/t ≤ 2 := by
    rw [div_le_iff₀ ht]
    have h₁ : s ≤ 2 * (q-1) := by
      unfold s
      rw [div_le_iff₀ hq0]
      linarith only [sq_nonneg (q-1)]
    have h₂ : q-1 ≤ t := by
      unfold t
      rw [le_div_iff₀ hr0]
      have hr2 : r ≤ 2 := by nlinarith only [hrq, hq2, sq_nonneg (r-2)]
      linarith only [mul_le_mul_of_nonneg_left hr2 (sub_nonneg.mpr hq1.le)]
    linarith only [h₁, h₂]
  have hA : (q/(q-1))^2 * (s/t)^2 ≤ 36*T := by
    have hB := prefactor hτ (log_scale hT hτ' hlog) hq hq2
    refine (mul_le_mul hB (pow_le_pow_left₀ (div_pos hs0 ht).le hratio 2)
      (sq_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine ⟨s, hs0, hs1, rfl, ?_, ?_⟩
  · linarith only [mul_le_mul hs hscale (by positivity) hs0.le]
  intro R m hnm hm
  have hes : s^2 = (q^2-1)^2/q^2 := by unfold s; rw [div_pow]
  have het : t^2 = 4*((q-1)^2/q) := by unfold t; rw [div_pow, mul_pow, hrq]; ring
  have hmroot : 10/9*T ≤ √(m:ℝ) := hscale.trans (Real.sqrt_le_sqrt (by exact_mod_cast hnm))
  have he : 2 * (t-s) * √(m:ℝ) ≤ -(T*τ^3)/16 := by
    linarith only [mul_le_mul hgap hmroot (by positivity) (sub_nonneg.mpr hts)]
  rw [← exp_cast_sq τ]
  refine (second_le_first hm hq1 ht hts hs1 hes het).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (first_nonneg (by nlinarith only [hq1, sq_nonneg (q-1)] : 1 < q^2) R m)
  exact mul_le_mul hA (Real.exp_le_exp.mpr he) (exp_pos _).le (by positivity)

end TheoremP.Tilt.Sharp
