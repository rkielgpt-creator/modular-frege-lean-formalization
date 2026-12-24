module

public import TheoremP.PrimeBranching

@[expose] public section

/-!
# Bounding the exceptional mass at two consecutive board sizes

The two factors in each rectangular tableau weight are compared with
their own squared counts, at sizes n and n+B respectively.  The top-row
shift is injective, so the second sum can be enlarged to that full level.
-/

noncomputable section
open Classical Finset Real
namespace TheoremP.Tilt.Prime
open TheoremP.Count

variable {R n B j s₀ : ℕ} {c : Rows} {τ q : ℝ}

lemma extend_cfun (a B : ℕ) (lam : Nat.Partition j) :
    extend (cfun a lam) B = cfun (a+B) lam := by
  funext i
  cases i <;> simp [cfun]

lemma sum_partition (hR : n ≤ R) (F : Rows → ℝ) :
    ∑ c ∈ level R n, F c = ∑ j ∈ range (n+1), ∑ lam : Nat.Partition j,
      if pfirst lam ≤ n-j then F (cfun (n-j) lam) else 0 := by
  have hmap : ∀ c ∈ level R n, n - c 0 ∈ range (n+1) :=
    fun c _ => mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun c => n - c 0) hmap]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sum_filter]
  symm
  refine sum_bij (fun lam _ => cfun (n-j) lam) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro lam hshape
    refine mem_filter.mpr ⟨mem_level.mpr (cfun_valid hR hjn lam (mem_filter.mp hshape).2),?_⟩
    simp [cfun]; omega
  · intro lam _ ν _ he
    exact cfun_inj _ he
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    obtain ⟨lam,hshape,hd'⟩ := cfun_exists (mem_level.mp hd) he
    exact ⟨lam,mem_filter.mpr ⟨mem_univ _,hshape⟩,hd'⟩

lemma rect_term (hR : n ≤ R) (hj : j ≤ n) (lam : Nat.Partition j)
    (hs : pfirst lam ≤ n-j) (B : ℕ) (τ : ℝ) :
    exp (-τ * n) * (paths R n (cfun (n-j) lam) *
      (exp τ ^ (cfun (n-j) lam 0) * paths R (n+B) (extend (cfun (n-j) lam) B))) =
    exp (-τ * j) *
      ((numSYT ((n-j+B) :: prows lam) : ℝ) * numSYT ((n-j) :: prows lam)) := by
  rw [extend_cfun, paths, paths, card_LW_cfun lam hs (by omega) (by omega),
    card_LW_cfun lam (by omega) (by omega) (by omega), exp_splitting hj]
  rw [show cfun (n-j) lam 0 = n-j from rfl, ← Real.exp_nat_mul, mul_comm τ]
  ring

theorem mixed_total (hR : n ≤ R) (B : ℕ) (τ : ℝ) :
    exp (-τ * n) * mixed R n B (exp τ) =
    ∑ j ∈ range (n+1), exp (-τ * j) * (h n B j : ℝ) := by
  rw [mixed, sum_partition hR]
  simp only [h, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun lam _ => ?_
  by_cases hs : pfirst lam ≤ n-j
  · rw [ite_eq_left hs, ite_eq_left hs, Nat.cast_mul]
    exact rect_term hR (Nat.le_of_lt_succ (mem_range.mp hj)) lam hs B τ
  · simp [hs]

def exceptional (R n B s₀ : ℕ) (τ : ℝ) : ℝ :=
  ∑ c ∈ level R n, if c 0 < c 1 + s₀ then
    paths R n c * (exp τ ^ (c 0) * paths R (n+B) (extend c B)) else 0

theorem exceptional_total (hR : n ≤ R) (B s₀ : ℕ) (τ : ℝ) :
    exp (-τ * n) * exceptional R n B s₀ τ =
    ∑ j ∈ range (n+1), exp (-τ * j) * ((h n B j : ℝ) - hGood n B s₀ j) := by
  rw [exceptional, sum_partition hR]
  simp only [h, hGood, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun lam _ => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have hb : cfun (n-j) lam 0 < cfun (n-j) lam 1 + s₀ ↔ n-j < pfirst lam + s₀ := by
    simp [cfun, pfirst_eq]
  by_cases hs : pfirst lam ≤ n-j
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases hg : pfirst lam + s₀ ≤ n-j
    · have hgood : pfirst lam + s₀ ≤ n-j ∧ j ≤ n := ⟨hg,hjn⟩
      have hno : ¬ (cfun (n-j) lam 0 < cfun (n-j) lam 1 + s₀) :=
        fun h => (not_lt.mpr hg) (hb.mp h)
      simp only [ite_eq_left hgood, ite_eq_right hno, sub_self, mul_zero]
    have hbad : ¬ (pfirst lam + s₀ ≤ n-j ∧ j ≤ n) := fun hv => hg hv.1
    rw [ite_eq_right hbad, ite_eq_left (hb.mpr (lt_of_not_ge hg)), Nat.cast_zero,
      sub_zero, Nat.cast_mul]
    exact rect_term hR hjn lam hs B τ
  · have hg : ¬ (pfirst lam + s₀ ≤ n-j ∧ j ≤ n) := by omega
    simp [hs, hg]

/-- Both the original and the shifted pair weights dominate the tilt
after the gap penalty, which is charged only on the original diagram. -/
lemma pair_cover (hτ : 0 < τ) (hR : 1 ≤ R) (hb : c 0 < c 1 + s₀) (B : ℕ) :
    exp τ ^ (c 0) ≤ exp (τ * s₀ / 2) * pairW R (exp (τ/2)) (extend c B) := by
  have hq : 1 < exp (τ/2) := Real.one_lt_exp_iff.mpr (half_pos hτ)
  have hp := pair_ge hq (extend c B) (mem_range.mpr (show 0 < R+1 by omega))
    (mem_range.mpr (show 1 < R+1 by omega)) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  have hg : (c 0 : ℝ) + 1 ≤ c 1 + (s₀ : ℝ) + B := by
    exact_mod_cast (show c 0 + 1 ≤ c 1 + s₀ + B by omega)
  rw [z, z, extend_zero, show extend c B 1 = c 1 from extend_succ c B 0,
    pow_zero, div_one, pow_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left hg hτ.le]

lemma pair_image_le (R n B : ℕ) (hq : 1 < q) :
    ∑ c ∈ level R n, paths R (n+B) (extend c B) ^ 2 * pairW R q (extend c B) ≤
    secondMoment R q (n+B) := by
  let f : Rows → Rows := fun c => extend c B
  have hi : Set.InjOn f (level R n : Set Rows) := (extend_inj B).injOn
  have hsub : (level R n).image f ⊆ level R (n+B) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    exact mem_level.mpr (extend_valid (mem_level.mp hc) B)
  let W : Rows → ℝ := fun c => paths R (n+B) c ^ 2 * pairW R q c
  change ∑ c ∈ level R n, W (f c) ≤ ∑ d ∈ level R (n+B), W d
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
    mul_nonneg (sq_nonneg _) (pair_nonneg _ hq d)

lemma weighted_squares {A X Y W P Q H : ℝ} (hw : 0 ≤ W)
    (hp : W ≤ H * P) (hq : W ≤ H * Q) :
    2 * A * (X * (W * Y)) ≤ H * (A^2 * (X^2 * P) + Y^2 * Q) := by
  linarith only [mul_nonneg hw (sq_nonneg (A*X-Y)),
    mul_le_mul_of_nonneg_left hp (sq_nonneg (A*X)),
    mul_le_mul_of_nonneg_left hq (sq_nonneg Y)]

/-- A two-level bound for arbitrary positive tilt and arbitrary gap. -/
theorem exceptional_pairs (hR : 1 ≤ R) (hτ : 0 < τ) (n B s₀ : ℕ) (A : ℝ) :
    2 * A * exceptional R n B s₀ τ ≤ exp (τ * s₀ / 2) *
      (A^2 * secondMoment R (exp (τ/2)) n + secondMoment R (exp (τ/2)) (n+B)) := by
  have hq : 1 < exp (τ/2) := Real.one_lt_exp_iff.mpr (half_pos hτ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pair_image_le R n B hq)) (exp_pos _).le)
  rw [exceptional, secondMoment, moment, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hb : c 0 < c 1 + s₀
  · rw [ite_eq_left hb]
    have hp := pair_cover hτ hR hb 0
    rw [extend_nil] at hp
    exact weighted_squares (by positivity) hp (pair_cover hτ hR hb B)
  · rw [ite_eq_right hb, mul_zero]
    have := pair_nonneg R hq c
    have := pair_nonneg R hq (extend c B)
    positivity

end TheoremP.Tilt.Prime
