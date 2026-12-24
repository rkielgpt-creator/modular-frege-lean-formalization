module

public import TheoremP.CitedPlancherel

@[expose] public section

/-!
# Branching for the top-row shift

The only exceptional case is a tied first row.  In that case the first
row of the unshifted diagram cannot be removed, so the lower estimate
has a positive remainder.  All nonfirst-row terms cancel exactly.
-/

noncomputable section
open Classical Finset Real
namespace TheoremP.Tilt.Prime
open TheoremP.Count

variable {R n B : ℕ} {c : Rows} {q : ℝ}

def extend (c : Rows) (B : ℕ) : Rows :=
  fun i => c i + if i = 0 then B else 0

@[simp] lemma extend_zero (c : Rows) (B : ℕ) : extend c B 0 = c 0 + B := by
  simp [extend]

@[simp] lemma extend_succ (c : Rows) (B i : ℕ) : extend c B (i+1) = c (i+1) := by
  simp [extend]

@[simp] lemma extend_nil (c : Rows) : extend c 0 = c := by
  funext i
  simp [extend]

lemma extend_inj (B : ℕ) : Function.Injective (fun c => extend c B) := by
  intro c d he
  funext i
  cases i with
  | zero => simpa using congrFun he 0
  | succ i => simpa using congrFun he (i+1)

lemma extend_valid (hc : Valid R n c) (B : ℕ) : Valid R (n+B) (extend c B) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i)
    · simpa using (hc.anti 0).trans (Nat.le_add_right _ B)
    · simpa using hc.anti (i+1)
  · intro i hi
    have hne : i ≠ 0 := by omega
    simp [extend, hne, hc.tail i hi]
  · simp [extend, sum_add_distrib, hc.size]

lemma dec_extend_first (c : Rows) (B : ℕ) :
    dec (extend c (B+1)) 0 = extend c B := by
  funext i
  cases i <;> simp

lemma extend_dec_first (hp : 0 < c 0) (B : ℕ) :
    extend (dec c 0) (B+1) = extend c B := by
  funext i
  cases i with
  | zero => simp only [extend_zero, dec_same]; omega
  | succ i => simp

lemma dec_extend_tail (c : Rows) (B i : ℕ) :
    dec (extend c B) (i+1) = extend (dec c (i+1)) B := by
  funext j
  cases j with
  | zero => simp
  | succ j =>
    by_cases he : j = i
    · subst j; simp
    · simp [he]

lemma paths_nonneg (R n : ℕ) (c : Rows) : 0 ≤ paths R n c := by
  unfold paths
  positivity

/-- The two shifted tableau counts, with the tilt measured before shifting. -/
def mixed (R n B : ℕ) (q : ℝ) : ℝ :=
  ∑ c ∈ level R n, paths R n c * (q ^ (c 0) * paths R (n+B) (extend c B))

lemma mixed_nonneg (R n B : ℕ) (hq : 0 < q) : 0 ≤ mixed R n B q := by
  exact sum_nonneg fun _ _ => mul_nonneg (paths_nonneg _ _ _)
    (mul_nonneg (pow_nonneg hq.le _) (paths_nonneg _ _ _))

lemma first_le_mixed (R n : ℕ) (hq : 1 < q) :
    firstMoment R q n ≤ mixed R n 0 q := by
  rw [firstMoment, moment, mixed, mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [extend_nil, Nat.add_zero]
  calc
    _ = (paths R n c)^2 * ((q-1)/q * oneW R q c) := by ring
    _ ≤ (paths R n c)^2 * q ^ (c 0) :=
      mul_le_mul_of_nonneg_left (weighted_one_le (mem_level.mp hc) hq) (sq_nonneg _)
    _ = _ := by ring

/-- Branch at the larger shape and cancel the nonfirst corners. -/
lemma local_shift (hc : Valid R (n+1) c) (hq : 1 < q) (B : ℕ) :
    (∑ d ∈ lower R (n+1) c, q ^ (d 0) * paths R (n+(B+1)) (extend d (B+1))) +
        (1 - q⁻¹) * (q ^ (c 0) * paths R (n+1+B) (extend c B)) ≤
      q ^ (c 0) * paths R (n+1+(B+1)) (extend c (B+1)) := by
  have hu : Valid R (n+1+B+1) (extend c (B+1)) := extend_valid hc (B+1)
  have hrem : CanRem (extend c (B+1)) 0 := by
    have := hc.anti 0
    simp only [CanRem, extend_zero, extend_succ]
    omega
  have hq0 : 0 < q := by linarith
  have he : n+(B+1) = n+1+B := by omega
  rw [he, ← Nat.add_assoc (n+1) B 1, ← paths_up hu, sum_lower hu, sum_lower hc]
  rw [sum_range_succ', sum_range_succ', if_pos hrem, dec_extend_first, mul_add, mul_sum]
  have htail (i : ℕ) :
      (if CanRem c (i+1) then q ^ (dec c (i+1) 0) *
         paths R (n+1+B) (extend (dec c (i+1)) (B+1)) else 0) =
      q ^ (c 0) * (if CanRem (extend c (B+1)) (i+1) then
         paths R (n+1+B) (dec (extend c (B+1)) (i+1)) else 0) := by
    simp [CanRem, dec_extend_tail, mul_ite]
  simp only [htail]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  by_cases hr : CanRem c 0
  · rw [if_pos hr, extend_dec_first hr.pos, dec_same]
    have heq : q ^ (c 0 - 1) = q⁻¹ * q ^ (c 0) := by
      conv_rhs => rhs; rw [← Nat.sub_add_cancel hr.pos, pow_succ]
      field_simp
    rw [heq]
    exact le_of_eq (by ring)
  · rw [if_neg hr, zero_add]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (paths_nonneg _ _ _))
      (sub_le_self _ (by positivity))

/-- The lower recurrence for rectangular tilt.  No restriction on the shift. -/
theorem mixed_step (hn : n ≤ R) (hq : 1 < q) (B : ℕ) :
    ((n:ℝ)+1) * mixed R n (B+1) q + (1 - q⁻¹) * mixed R (n+1) B q ≤
      mixed R (n+1) (B+1) q := by
  let W : Rows → ℝ := fun d => q ^ (d 0) * paths R (n+(B+1)) (extend d (B+1))
  have hbase : ((n:ℝ)+1) * mixed R n (B+1) q =
      ∑ c ∈ level R (n+1), paths R (n+1) c * ∑ d ∈ lower R (n+1) c, W d := by
    simp only [mul_sum]
    rw [← sum_edges R n (fun d c => paths R (n+1) c * W d)]
    rw [mixed, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_mul, paths_down (mem_level.mp hd) hn, mul_assoc]
  rw [hbase, mixed, mixed, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  rw [mul_left_comm (1 - q⁻¹), ← mul_add]
  exact mul_le_mul_of_nonneg_left (local_shift (mem_level.mp hc) hq B)
    (paths_nonneg _ _ _)

end TheoremP.Tilt.Prime
