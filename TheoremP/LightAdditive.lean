module

public import TheoremP.LightSampling

@[expose] public section

/-!
# Additive two-sided tail for sampling without replacement
(for item 1 of the unrestricted 6d−9 port list: the fourth sampling property)

`AdaptiveSharp.md`, "Sampling", fourth property: the degree of a vertex into the sampled
opposite side, divided by the sample size, differs from its original density by at most
`1/64`, by "the usual sample-without-replacement estimate".  From `Light.chernoff`:

* `upper_additive`: for weights in `[0, 1]`, a uniform `k`-subset `v` of `s` and
  `ν = (k / |s|) * ∑ x ∈ s, w x`, `P(∑ x ∈ v, w x ≥ ν + k δ) ≤ exp (-(k δ²) / 8)`
  for `0 ≤ δ ≤ 1`.
* `lower_additive`: `P(∑ x ∈ v, w x ≤ ν - k δ) ≤ exp (-(k δ²) / 8)`.
* `two_sided_additive`: `P(k δ ≤ |∑ x ∈ v, w x - ν|) ≤ 2 exp (-(k δ²) / 8)`.
* `density_tail`, `density_tail_64`: the same for the number of sampled points of a subset;
  at `δ = 1/64` the failure probability is at most `2 exp (-k / 2^15)`.
* `count_tail`: at least `u` sampled points of a subset with expectation `≤ ν ≤ u` has
  probability at most `(e ν / u) ^ u` (first sampling property).

Not here: the four sampling properties themselves (the restriction of the board, the
degree classes, the union bound over the unions of diffuse parts).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light
open Finset Real Classical

variable {α : Type} [DecidableEq α] {s : Finset α} {k : ℕ}

lemma exp_sub_one_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1/2) : exp a - 1 ≤ a + 2*a^2 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  have h := (exp_bound_div_one_sub_of_interval' hpos (by linarith)).le
  have h1a : 0 < 1 - a := by linarith
  have : 1/(1-a) ≤ 1 + a + 2*a^2 := by
    rw [div_le_iff₀ h1a]
    nlinarith [sq_nonneg a, mul_nonneg hpos.le (sq_nonneg a)]
  linarith

lemma mean_le (hk : k ≤ s.card) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) :
    0 ≤ ((k:ℝ)/s.card) * ∑ x ∈ s, w x ∧ ((k:ℝ)/s.card) * ∑ x ∈ s, w x ≤ k := by
  have hS0 : 0 ≤ ∑ x ∈ s, w x := sum_nonneg fun x hx => (hw x hx).1
  have hS1 : ∑ x ∈ s, w x ≤ s.card := by
    calc ∑ x ∈ s, w x ≤ ∑ _x ∈ s, (1:ℝ) := sum_le_sum fun x hx => (hw x hx).2
      _ = s.card := by simp
  refine ⟨mul_nonneg (by positivity) hS0, ?_⟩
  rcases Nat.eq_zero_or_pos s.card with h | h
  · have : k = 0 := by omega
    simp [this]
  · have hc : (0:ℝ) < s.card := Nat.cast_pos.mpr h
    calc ((k:ℝ)/s.card) * ∑ x ∈ s, w x ≤ ((k:ℝ)/s.card) * s.card :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = k := div_mul_cancel₀ _ hc.ne'

/-- **Upper additive tail.** -/
theorem upper_additive (hk : k ≤ s.card) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    prob (s.powersetCard k)
      (fun v => ((k:ℝ)/s.card) * (∑ x ∈ s, w x) + k*δ ≤ ∑ x ∈ v, w x) ≤
      exp (-(k*δ^2)/8) := by
  set ν := ((k:ℝ)/s.card) * ∑ x ∈ s, w x with hν
  obtain ⟨hν0, hνk⟩ := mean_le hk w hw
  have ha0 : 0 ≤ δ/4 := by linarith
  refine (chernoff hk one_pos ha0 w hw le_rfl (ν + k*δ)).trans (exp_le_exp.mpr ?_)
  rw [div_one]
  have he := exp_sub_one_le ha0 (by linarith)
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (exp (δ/4) - 1) * ν ≤ (δ/4 + 2*(δ/4)^2) * ν := mul_le_mul_of_nonneg_right he hν0
  have h3 : 2*(δ/4)^2 * ν ≤ 2*(δ/4)^2 * k := mul_le_mul_of_nonneg_left hνk (by positivity)
  nlinarith

/-- **Lower additive tail.** -/
theorem lower_additive (hk : k ≤ s.card) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    prob (s.powersetCard k)
      (fun v => ∑ x ∈ v, w x ≤ ((k:ℝ)/s.card) * (∑ x ∈ s, w x) - k*δ) ≤
      exp (-(k*δ^2)/8) := by
  have hw' : ∀ x ∈ s, 0 ≤ 1 - w x ∧ 1 - w x ≤ 1 := fun x hx => by
    have := hw x hx; constructor <;> linarith
  have hup := upper_additive hk (fun x => 1 - w x) hw' h0 h1
  have hmean : ((k:ℝ)/s.card) * ∑ x ∈ s, (1 - w x) =
      k - ((k:ℝ)/s.card) * ∑ x ∈ s, w x := by
    rw [sum_sub_distrib, mul_sub]
    congr 1
    rcases Nat.eq_zero_or_pos s.card with h | h
    · have : k = 0 := by omega
      simp [this]
    · have hc : (0:ℝ) < s.card := Nat.cast_pos.mpr h
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact div_mul_cancel₀ _ hc.ne'
  refine le_trans ?_ hup
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
  rw [mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hcard : v.card = k := (mem_powersetCard.mp hv.1).2
  have hsum : ∑ x ∈ v, (1 - w x) = k - ∑ x ∈ v, w x := by
    rw [sum_sub_distrib]; simp [hcard]
  rw [hmean, hsum]
  linarith [hv.2]

/-- **Two-sided additive tail.** -/
theorem two_sided_additive (hk : k ≤ s.card) (w : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    prob (s.powersetCard k)
      (fun v => k*δ ≤ |∑ x ∈ v, w x - ((k:ℝ)/s.card) * (∑ x ∈ s, w x)|) ≤
      2 * exp (-(k*δ^2)/8) := by
  have hu := upper_additive hk w hw h0 h1
  have hl := lower_additive hk w hw h0 h1
  unfold prob at hu hl ⊢
  rw [two_mul]
  have hsub : (s.powersetCard k).filter
      (fun v => k*δ ≤ |∑ x ∈ v, w x - ((k:ℝ)/s.card) * (∑ x ∈ s, w x)|) ⊆
      (s.powersetCard k).filter
        (fun v => ((k:ℝ)/s.card) * (∑ x ∈ s, w x) + k*δ ≤ ∑ x ∈ v, w x) ∪
      (s.powersetCard k).filter
        (fun v => ∑ x ∈ v, w x ≤ ((k:ℝ)/s.card) * (∑ x ∈ s, w x) - k*δ) := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hv.2 with h | h
    · exact Or.inr ⟨hv.1, by linarith⟩
    · exact Or.inl ⟨hv.1, by linarith⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hc : (0:ℝ) ≤ (s.powersetCard k).card := Nat.cast_nonneg _
  calc _ ≤ (((s.powersetCard k).filter
        (fun v => ((k:ℝ)/s.card) * (∑ x ∈ s, w x) + k*δ ≤ ∑ x ∈ v, w x)).card +
      ((s.powersetCard k).filter
        (fun v => ∑ x ∈ v, w x ≤ ((k:ℝ)/s.card) * (∑ x ∈ s, w x) - k*δ)).card : ℝ) /
        (s.powersetCard k).card :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) hc
    _ = _ := add_div _ _ _
    _ ≤ _ := add_le_add hu hl

/-- **Density form.**  For a subset `D` of the population and a uniform `k`-subset `v`,
the number of sampled points of `D` differs from `k |D| / |s|` by at least `k δ` with
probability at most `2 exp (-(k δ²) / 8)`. -/
theorem density_tail (hk : k ≤ s.card) (D : Finset α) (hD : D ⊆ s) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) :
    prob (s.powersetCard k)
      (fun v => k*δ ≤ |((v ∩ D).card : ℝ) - ((k:ℝ)/s.card) * D.card|) ≤
      2 * exp (-(k*δ^2)/8) := by
  have h := two_sided_additive hk (fun x => if x ∈ D then (1:ℝ) else 0)
    (fun x _ => by split_ifs <;> norm_num) h0 h1
  have e1 : ∀ v : Finset α, ∑ x ∈ v, (if x ∈ D then (1:ℝ) else 0) = (v ∩ D).card := by
    intro v
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
  have e2 : ∑ x ∈ s, (if x ∈ D then (1:ℝ) else 0) = D.card := by
    rw [e1, inter_eq_right.mpr hD]
  simp only [e1, inter_eq_right.mpr hD] at h
  exact h

/-- The fourth sampling property at `δ = 1/64`: failure probability at most
`2 exp (-k / 2^15)`. -/
theorem density_tail_64 (hk : k ≤ s.card) (D : Finset α) (hD : D ⊆ s) :
    prob (s.powersetCard k)
      (fun v => (k:ℝ)/64 ≤ |((v ∩ D).card : ℝ) - ((k:ℝ)/s.card) * D.card|) ≤
      2 * exp (-(k:ℝ)/2^15) := by
  have h := density_tail hk D hD (δ := 1/64) (by norm_num) (by norm_num)
  have e : -((k:ℝ)*(1/64)^2)/8 = -(k:ℝ)/2^15 := by norm_num; ring
  rw [e] at h
  simpa only [mul_one_div] using h

/-- **Count form of the multiplicative tail.**  If the expected number of sampled points
of `D` is at most `ν ≤ u`, then at least `u` of them are sampled with probability at most
`(e ν / u) ^ u`.  (First sampling property: few vertices of the classes remain free.) -/
theorem count_tail (hk : k ≤ s.card) (D : Finset α) (hD : D ⊆ s) {u ν : ℝ}
    (hν : ((k:ℝ)/s.card) * D.card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (s.powersetCard k) (fun v => u ≤ ((v ∩ D).card : ℝ)) ≤ (exp 1*ν/u)^u := by
  have e1 : ∀ v : Finset α, ∑ x ∈ v, (if x ∈ D then (1:ℝ) else 0) = (v ∩ D).card := by
    intro v
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
  have h := optimized_tail hk one_pos (fun x => if x ∈ D then (1:ℝ) else 0)
    (fun x _ => by split_ifs <;> norm_num) (ν := ν) (u := u)
    (by rw [e1, inter_eq_right.mpr hD]; exact hν) hp hu
  simp only [e1, div_one] at h
  exact h

end TheoremP.Light
