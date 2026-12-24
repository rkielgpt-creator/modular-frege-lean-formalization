module

public import TheoremP.PrimeBranching
public import TheoremP.PrimeLaguerre

@[expose] public section

/-!
# Uniform lower comparison for the rectangular moment

Freeze the slope at the desired final board size n and shift B. The
power (C k)^b times the ordinary moment is a lower comparison on the
whole rectangle k ≤ n, b ≤ B.  This avoids a loss for every added box.
-/

noncomputable section
open Classical Finset Real
namespace TheoremP.Tilt.Prime

variable {R n k B b : ℕ} {q s T τ : ℝ}

lemma first_nonneg (R k : ℕ) (hq : 1 < q) : 0 ≤ firstMoment R q k := by
  have hq0 : 0 < q := by linarith
  exact mul_nonneg (div_nonneg (by linarith) hq0.le)
    (sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (one_pos hq R c).le)

private lemma power_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (b : ℕ) :
    y^(b+1) - x^(b+1) ≤ ((b:ℝ)+1) * (y-x) * y^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := mul_le_mul_of_nonneg_right ih (hx.trans hxy)
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxy (b+1)) (sub_nonneg.mpr hxy)
    rw [Nat.cast_succ, pow_succ y (b+1), pow_succ x (b+1)]
    simp only [pow_succ] at hp h ⊢
    linarith only [h, hp]

private lemma compare_step {x D u a F G : ℝ}
    (hx : 0 ≤ x) (hD : 0 ≤ D) (hu : 0 ≤ u) (hG : 0 ≤ G)
    (ha : D * (u + ((b:ℝ)+1)) ≤ a)
    (hd : (x+1-u) * G ≤ (x+1)^2 * F) :
    (D*(x+1))^(b+1) * G ≤
      (x+1) * ((D*x)^(b+1) * F) + a * ((D*(x+1))^b * G) := by
  have hle : D*x ≤ D*(x+1) := by linarith
  have hx0 : 0 ≤ D*x := by positivity
  have hp := power_gap hx0 hle b
  rw [show D*(x+1)-D*x = D by ring] at hp
  have hd' := mul_le_mul_of_nonneg_left hd (pow_nonneg hx0 (b+1))
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hle (b+1))
    (mul_nonneg hu hG)
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (x+1)*G by positivity)
  have ha' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (x+1)*(D*(x+1))^b*G by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by positivity)
  simp only [pow_succ] at hu' hp' hd' ⊢
  linarith only [hd', hu', hp', ha']

lemma frozen_shift (hn : n ≤ R) (hq : 1 < q)
    (hs : 0 < s) (hs' : s ≤ 1) (heq : s^2 = (q-1)^2/q)
    {D : ℝ} (hD : 0 ≤ D) (ha : D * (s * √(n:ℝ) + B) ≤ 1 - q⁻¹)
    (hb : b ≤ B) (hk : k ≤ n) :
    (D*(k:ℝ))^b * firstMoment R q k ≤ mixed R k b q := by
  induction b generalizing k with
  | zero => simpa using first_le_mixed R k hq
  | succ b ih =>
    induction k with
    | zero =>
      simpa using mixed_nonneg R 0 (b+1) (show 0 < q by linarith)
    | succ k ihk =>
      have hprev := ihk (by omega)
      have hside := ih (by omega) hk
      have hd := Sharp.first_diff (show k+1 ≤ R by omega) hq hs hs' heq
      have hle : s * √((k:ℝ)+1) + ((b:ℝ)+1) ≤ s * √(n:ℝ) + B := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hs.le) ?_
        · exact_mod_cast hk
        · exact_mod_cast hb
      have ha' := (mul_le_mul_of_nonneg_left hle hD).trans ha
      have hpos : 0 ≤ 1 - q⁻¹ := by
        rw [sub_nonneg, ← one_div, div_le_iff₀ (by linarith : 0 < q), one_mul]
        exact hq.le
      rw [Nat.cast_succ]
      refine le_trans (compare_step (by positivity) hD (by positivity)
        (first_nonneg _ _ hq) ha' hd) ?_
      refine le_trans ?_ (mixed_step (show k ≤ R by omega) hq b)
      rw [Nat.cast_succ] at hside
      exact add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity))
        (mul_le_mul_of_nonneg_left hside hpos)

private lemma slope_bound (hT : 0 < T) (hτ : 0 < τ) (hs : 0 < s)
    (hn : 0 < (n:ℝ)) (hscale : τ*T ≤ s*√(n:ℝ))
    (hsq : s = (exp (τ/2)^2 - 1) / exp (τ/2)) (B : ℕ) :
    √(n:ℝ) * exp (-(τ/2) - (B:ℝ)/(τ*T)) ≤
      (1 - (exp τ)⁻¹) / (s*√(n:ℝ) + B) * n := by
  have hfactor : 1 - (exp τ)⁻¹ = s * exp (-(τ/2)) := by
    rw [hsq, Real.exp_neg, ← exp_cast_sq τ]
    field_simp
  have hscale' : 1 + (B:ℝ) / (s*√(n:ℝ)) ≤ exp ((B:ℝ)/(τ*T)) := by
    rw [add_comm]
    exact le_trans (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hscale) le_rfl)
      (Real.add_one_le_exp _)
  rw [hfactor, Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hscale' (by positivity))
  exact le_of_eq (by
    conv_rhs => lhs; rhs; rw [← Real.sq_sqrt hn.le]
    field_simp
    <;> ring)

theorem mixed_lower (hn : n ≤ R) (hn0 : 0 < (n:ℝ)) (hT : 0 < T) (hτ : 0 < τ)
    (hs : 0 < s) (hs' : s ≤ 1) (hsq : s = (exp (τ/2)^2 - 1) / exp (τ/2))
    (hscale : τ*T ≤ s*√(n:ℝ)) (B : ℕ) :
    (√(n:ℝ))^B * exp (-(τ * B / 2 + (B:ℝ)^2 / (τ*T))) * firstMoment R (exp τ) n ≤
      mixed R n B (exp τ) := by
  let D := (1 - (exp τ)⁻¹) / (s*√(n:ℝ) + B)
  have hq : 1 < exp τ := Real.one_lt_exp_iff.mpr hτ
  have heq : s^2 = (exp τ-1)^2 / exp τ := by
    rw [hsq, div_pow, exp_cast_sq]
  have hD : 0 ≤ D := by
    apply div_nonneg _ (by positivity)
    rw [sub_nonneg, ← one_div, div_le_iff₀ (exp_pos _), one_mul]
    exact hq.le
  have ha : D * (s*√(n:ℝ) + B) ≤ 1 - (exp τ)⁻¹ := by
    unfold D
    rw [div_mul_cancel₀ _ (by positivity)]
  refine le_trans ?_ (frozen_shift hn hq hs hs' heq hD ha le_rfl le_rfl)
  refine mul_le_mul_of_nonneg_right ?_ (first_nonneg _ _ hq)
  have h := slope_bound hT hτ hs hn0 hscale hsq B
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h B)
  rw [mul_pow, ← Real.exp_nat_mul]
  exact le_of_eq (congrArg (fun x : ℝ => (√(n:ℝ))^B * exp x) (by ring))

end TheoremP.Tilt.Prime
