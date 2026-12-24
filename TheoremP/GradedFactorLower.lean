module

public import TheoremP.PrimeSimpleFactor

@[expose] public section

/-! A necessary scale for the explicit moment estimate at bounded tilt. -/
noncomputable section
namespace TheoremP

/-- The positive term τ b / 2 alone forces the stated lower bound on T. -/
theorem endpoint_factor_lower {T b s τ D : ℝ} (hT : 2 ≤ T) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (ht : 0 < τ) (hd : 0 < D) (htd : τ*D ≤ 1/2)
    (hf : PrimeTilt.simpleFactor T b s τ < 1) : 32*b*D^2 < T := by
  have hT0 : 0 < T := by linarith
  unfold PrimeTilt.simpleFactor at hf
  have hneg := Real.exp_lt_one_iff.mp
    (lt_of_le_of_lt (le_mul_of_one_le_left (Real.exp_pos _).le
      (show 1 ≤ 36*T by linarith)) hf)
  have hpull : 8*b < T*τ^2 := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hneg, show 0 ≤ τ*s/2 by positivity,
      show 0 ≤ 2*b^2/(τ*T) by positivity, show 0 ≤ 2*b/T by positivity]
  have hsq := pow_le_pow_left₀ (by positivity) htd 2
  linarith only [mul_lt_mul_of_pos_right hpull (pow_pos hd 2),
    mul_le_mul_of_nonneg_left hsq hT0.le]

end TheoremP
