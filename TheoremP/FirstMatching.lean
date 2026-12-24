module

public import TheoremP.LightFirst

@[expose] public section

/-!
# The first matching at the threshold `4096 t M` (referee's line B1)

`audits/base-ratio-read.md` §1 and §4 B1, MixedSwitching §Setup: on a `(2M+b) × 2M` board
with at most `2^r` sets, `t = 6 (r+1)`, some matching of `M` edges leaves every unhit set
with at most `4096 t M` free edges.  This is main's `Light.greedy` at another threshold.

* `first_matching_gen`: threshold `c t M` for any real `c ≥ 0` with `|I| < exp (c t / 6)`.
* `first_matching`: `c = 4096`, `|I| ≤ 2^r`, `t = 6 (r+1)`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical Real

variable {α β ι : Type} [DecidableEq α] [DecidableEq β] {F : ι → Finset (α × β)}

theorem first_matching_gen {I : Finset ι} {X : Finset α} {Y : Finset β}
    {M t b : ℕ} {c : ℝ} (hc : 0 ≤ c) (hM : 0 < M) (hb : b ≤ M)
    (hX : X.card = 2*M + b) (hY : Y.card = 2*M)
    (hI : (I.card:ℝ) < exp (c*t/6)) :
    ∃ H U V, Restricts X Y M H U V ∧ U.card = M+b ∧ V.card = M ∧
      ∀ i ∈ I, Disjoint (F i) H → (↑(F i ∩ U ×ˢ V).card : ℝ) ≤ c*t*M := by
  have hB : ((X ×ˢ Y).card : ℝ) ≤ 6*(M:ℝ)^2 := by
    rw [card_product, hX, hY]
    exact_mod_cast (show (2*M+b)*(2*M) ≤ 6*M^2 by nlinarith)
  obtain ⟨H, U, V, hr, hh⟩ := greedy F (c*t*M) (I := I) M (by omega) (by omega) hB
    (by positivity)
  obtain ⟨hu, hv⟩ := hr.sizes
  refine ⟨H, U, V, hr, by omega, by omega, ?_⟩
  have MR : (0:ℝ) < M := by exact_mod_cast hM
  have he : (M:ℝ) * (-(c*t*M)/(6*(M:ℝ)^2)) = -(c*t/6) := by field_simp
  rw [he, exp_neg, ← div_eq_mul_inv] at hh
  have ht' := hh.trans_lt ((div_lt_one (exp_pos _)).mpr hI)
  intro i hi hd
  by_contra! h
  have hm := card_pos.mpr (show ((active F (c*t*M) I U V).filter
      (fun i => Disjoint (F i) H)).Nonempty from
    ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, h⟩, hd⟩⟩)
  exact (not_le_of_gt ht') (by exact_mod_cast hm)

/-- **The first matching** of MixedSwitching §Setup. -/
theorem first_matching {I : Finset ι} {X : Finset α} {Y : Finset β}
    {M t b r : ℕ} (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hM : 0 < M) (hb : b ≤ M)
    (hX : X.card = 2*M + b) (hY : Y.card = 2*M) :
    ∃ H U V, Restricts X Y M H U V ∧ U.card = M+b ∧ V.card = M ∧
      ∀ i ∈ I, Disjoint (F i) H → (F i ∩ U ×ˢ V).card ≤ 4096*t*M := by
  have hlt : (I.card:ℝ) < exp ((4096:ℝ)*t/6) := by
    have h1 : (I.card:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hI
    have h2 : (2:ℝ)^r ≤ exp (r:ℝ) := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
    have h3 : exp (r:ℝ) < exp ((4096:ℝ)*t/6) := by
      apply exp_lt_exp.mpr
      have : (t:ℝ) = 6*((r:ℝ)+1) := by rw [ht]; push_cast; ring
      rw [this]
      have : (0:ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    linarith
  obtain ⟨H, U, V, hr, hu, hv, h⟩ := first_matching_gen (F := F) (c := 4096) (by norm_num) hM hb
    hX hY hlt
  exact ⟨H, U, V, hr, hu, hv, fun i hi hd => by exact_mod_cast h i hi hd⟩

end TheoremP.Light
