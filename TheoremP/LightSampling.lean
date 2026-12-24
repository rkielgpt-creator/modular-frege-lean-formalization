module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Weighted sampling without replacement

A uniform k-subset of an arbitrary finite population has joint inclusion
probabilities at most q^j, where q is the individual sampling probability.
The generating function comparison yields both weighted exponential tails.
-/
noncomputable section
namespace TheoremP.Light
open Finset Real Classical

variable {α : Type}

def prob (s : Finset α) (E : α → Prop) : ℝ :=
  ((s.filter E).card : ℝ) / s.card

lemma prob_count (s : Finset α) (E : α → Prop) [DecidablePred E] :
    prob s E = ((s.filter E).card : ℝ) / s.card := by
  unfold prob
  congr

lemma prob_sum (s : Finset α) (E : α → Prop) :
    prob s E = (∑ x ∈ s, if E x then (1:ℝ) else 0) / s.card := by
  unfold prob
  simp

lemma choose_step (n k : ℕ) :
    ((n.choose k : ℕ) : ℝ) =
      (↑((n+1).choose (k+1)) : ℝ) * ((k+1:ℕ) : ℝ) / ((n+1:ℕ) : ℝ) := by
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast Nat.add_one_mul_choose_eq n k

lemma choose_ratio {k n j : ℕ} (hk : k ≤ n) (hj : j ≤ k) :
    (↑((n-j).choose (k-j)) : ℝ) ≤ (n.choose k : ℝ)*((k:ℝ)/n)^j := by
  induction j generalizing n k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        have hn : k ≤ n := by omega
        have hq : (k:ℝ)/n ≤ ((k+1:ℕ):ℝ)/((n+1:ℕ):ℝ) := by
          by_cases he : n = 0
          · simp [he]; positivity
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          push_cast
          nlinarith [show (k:ℝ) ≤ n by exact_mod_cast hn]
        refine (ih hn (by omega)).trans ?_
        rw [choose_step n k,pow_succ]
        calc
          _ ≤ (↑((n+1).choose (k+1)) : ℝ) * ((k+1:ℕ) : ℝ) / ((n+1:ℕ) : ℝ) *
              (((k+1:ℕ):ℝ)/((n+1:ℕ):ℝ))^j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
          _ = _ := by ring

variable [DecidableEq α] {s t : Finset α} {k : ℕ}

theorem joint_count (hk : k ≤ s.card) (ht : t ⊆ s) :
    (↑(((s.powersetCard k).filter (t ⊆ ·)).card) : ℝ) ≤
      ((s.powersetCard k).card : ℝ)*((k:ℝ)/s.card)^t.card := by
  by_cases hj : t.card ≤ k
  · rw [card_filter_powersetCard_subset _ _ _ ht hj,card_powersetCard]
    exact choose_ratio hk hj
  · have h : (s.powersetCard k).filter (t ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu,h⟩ := mem_filter.mp hu
      exact hj ((card_le_card h).trans_eq (mem_powersetCard.mp hu).2)
    rw [h,card_empty,Nat.cast_zero]
    positivity

omit [DecidableEq α] in
lemma pop_pos (hk : k ≤ s.card) : (0 : ℝ) < (s.powersetCard k).card := by
  rw [card_powersetCard]
  exact_mod_cast Nat.choose_pos hk

theorem joint_prob (hk : k ≤ s.card) (ht : t ⊆ s) :
    prob (s.powersetCard k) (t ⊆ ·) ≤ ((k:ℝ)/s.card)^t.card := by
  rw [prob_count,div_le_iff₀ (pop_pos hk),mul_comm]
  exact joint_count hk ht

lemma singleton_count (hk : k ≤ s.card) {x : α} (hx : x ∈ s) :
    (↑(((s.powersetCard k).filter (x ∈ ·)).card) : ℝ) =
      ((s.powersetCard k).card : ℝ)*((k:ℝ)/s.card) := by
  cases k with
  | zero => simp
  | succ k =>
    have he : (s.powersetCard (k+1)).filter (x ∈ ·) =
        (s.powersetCard (k+1)).filter ({x} ⊆ ·) := by ext; simp
    rw [he,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx)
      (by simp),card_singleton,card_powersetCard]
    cases hn : s.card with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_one,Nat.succ_sub_one,choose_step n k]
      ring

lemma expected_weight (hk : k ≤ s.card) (w : α → ℝ) :
    (∑ u ∈ s.powersetCard k, ∑ x ∈ u, w x) / (s.powersetCard k).card =
      ((k:ℝ)/s.card) * ∑ x ∈ s, w x := by
  have he (u : Finset α) (hu : u ∈ s.powersetCard k) :
      ∑ x ∈ u, w x = ∑ x ∈ s, if x ∈ u then w x else 0 := by
    rw [← sum_filter]
    exact congrArg (fun t => ∑ x ∈ t, w x)
      (by ext x; simp; exact fun hx => (mem_powersetCard.mp hu).1 hx)
  rw [sum_congr rfl he,sum_comm,div_eq_iff (pop_pos hk).ne',mul_sum,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,singleton_count hk hx]
  ring

/-- Comparison to independent Bernoulli sampling for all nonnegative
product increments. Multiplying through avoids a denominator on the LHS. -/
lemma product_bound (hk : k ≤ s.card) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ u ∈ s.powersetCard k, ∏ x ∈ u, (1 + w x)) ≤
      ((s.powersetCard k).card : ℝ)*∏ x ∈ s, (1+((k:ℝ)/s.card)*w x) := by
  have he (u : Finset α) (hu : u ∈ s.powersetCard k) :
      ∏ x ∈ u, (1+w x) =
        ∑ t ∈ s.powerset, if t ⊆ u then ∏ x ∈ t, w x else 0 := by
    rw [prod_one_add,← sum_filter]
    have hs : s.powerset.filter (· ⊆ u) = u.powerset := by
      ext t
      simp only [mem_filter,mem_powerset, and_iff_right_iff_imp]
      exact fun ht => ht.trans (mem_powersetCard.mp hu).1
    rw [hs]
  rw [sum_congr rfl he,sum_comm,prod_one_add,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hts := mem_powerset.mp ht
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_mul_distrib,prod_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (joint_count hk hts)
    (prod_nonneg fun x hx => hw x (hts hx))

lemma exp_chord {a w A : ℝ} (hA : 0 < A) (hw : 0 ≤ w) (hu : w ≤ A) :
    exp (a*w/A) - 1 ≤ (exp a-1)/A * w := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0)
    (div_nonneg hw hA.le) (sub_nonneg.mpr ((div_le_one hA).mpr hu))
    (show w/A + (1-w/A) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  rw [show a*w/A=w/A*a by ring]
  exact (sub_le_sub_right h 1).trans_eq (by ring)

theorem mgf (hk : k ≤ s.card) {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ A) :
    (∑ u ∈ s.powersetCard k, exp (a*(∑ x ∈ u, w x)/A)) ≤
    ((s.powersetCard k).card : ℝ) *
      exp ((exp a-1)*(((k:ℝ)/s.card) * ∑ x ∈ s, w x)/A) := by
  let g (x : α) := exp (a*w x/A)-1
  have hg (x : α) (hx : x ∈ s) : 0 ≤ g x :=
    sub_nonneg.mpr (one_le_exp (by have := (hw x hx).1; positivity))
  have he (u : Finset α) : exp (a*(∑ x ∈ u, w x)/A) = ∏ x ∈ u, (1+g x) := by
    rw [mul_sum, div_eq_mul_inv,sum_mul, exp_sum]
    exact prod_congr rfl fun x _ => by unfold g; ring
  simp_rw [he]
  refine (product_bound hk g hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hq : 0 ≤ (k:ℝ)/s.card := by positivity
  calc
    _ ≤ ∏ x ∈ s, exp (((k:ℝ)/s.card) * ((exp a-1)/A * w x)) := by
      refine prod_le_prod₀ (fun x hx => add_nonneg zero_le_one (mul_nonneg hq (hg x hx))) ?_
      intro x hx
      rw [add_comm]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left
        (exp_chord hA (hw x hx).1 (hw x hx).2) hq) _).trans (add_one_le_exp _)
    _ = _ := by rw [← exp_sum,← mul_sum,← mul_sum]; ring


/-- Chernoff's inequality for fixed-size samples, with any upper bound ν
on the true mean and any nonnegative tilt a. -/
theorem chernoff (hk : k ≤ s.card) {A a ν : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ A)
    (hν : ((k:ℝ)/s.card) * (∑ x ∈ s, w x) ≤ ν) (u : ℝ) :
    prob (s.powersetCard k) (fun v => u ≤ ∑ x ∈ v, w x) ≤
      exp (((exp a-1)*ν-a*u)/A) := by
  let D := s.powersetCard k
  let E (v : Finset α) := u ≤ ∑ x ∈ v, w x
  have hp : (0:ℝ) < D.card := pop_pos hk
  have hm : ((D.filter E).card:ℝ) * exp (a*u/A) ≤
      ∑ v ∈ D, exp (a*(∑ x ∈ v, w x)/A) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun v => exp (a*(∑ x ∈ v, w x)/A)) ?_).trans ?_
    · intro v hv
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 ha) hA.le)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hh : ((D.filter E).card:ℝ) * exp (a*u/A) ≤
      (D.card:ℝ) * exp ((exp a-1)*ν/A) :=
    hm.trans ((mgf hk hA ha w hw).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        hν (sub_nonneg.mpr (one_le_exp ha))) hA.le)) hp.le))
  change prob D E ≤ _
  rw [prob_count,sub_div,exp_sub,div_le_div_iff₀ hp (exp_pos _),mul_comm _ (D.card:ℝ)]
  exact hh

theorem simple_tail (hk : k ≤ s.card) {A ν : ℝ} (hA : 0 < A)
    (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ A)
    (hν : ((k:ℝ)/s.card) * (∑ x ∈ s, w x) ≤ ν) (u : ℝ) :
    prob (s.powersetCard k) (fun v => u ≤ ∑ x ∈ v, w x) ≤ exp ((2*ν-u)/A) := by
  have hn : 0 ≤ ν := le_trans
    (mul_nonneg (by positivity) (sum_nonneg fun x hx => (hw x hx).1)) hν
  refine (chernoff hk hA (a:=1) (by norm_num) w hw hν u).trans (exp_le_exp.mpr ?_)
  apply div_le_div_of_nonneg_right _ hA.le
  rw [one_mul]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_three]) hn) _

theorem optimized_tail (hk : k ≤ s.card) {A u ν : ℝ} (hA : 0 < A)
    (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ A)
    (hν : ((k:ℝ)/s.card) * (∑ x ∈ s, w x) ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (s.powersetCard k) (fun v => u ≤ ∑ x ∈ v, w x) ≤ (exp 1*ν/u)^(u/A) := by
  have h0 : 0 < u := hp.trans_le hu
  have hlog : 0 ≤ log (u/ν) := log_nonneg ((one_le_div hp).mpr hu)
  refine (chernoff hk hA hlog w hw hν u).trans ?_
  rw [exp_log (by positivity),rpow_def_of_pos (by positivity),exp_le_exp,
    log_div (by positivity) h0.ne',log_mul (exp_pos _).ne' hp.ne',log_exp,
    log_div h0.ne' hp.ne']
  have he : (u/ν-1)*ν = u-ν := by field_simp
  rw [he]
  calc
    _ ≤ (u-(log u-log ν)*u)/A :=
      div_le_div_of_nonneg_right (by linarith) hA.le
    _ = _ := by ring

end TheoremP.Light
