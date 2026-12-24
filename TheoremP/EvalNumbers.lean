module

public import TheoremP.PHP
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# The numbers of paper §6: counting the corrections, and the asymptotics

* `wordSets N D`: the sets of at most `D` PHP variables; each gives one correction map
  `E_T` (the paper uses words of length `< D` in the edges; since the matching algebra is
  commutative with idempotent edges, a monomial acts through its set of variables).
* `card_wordSets_le`: `#wordSets + 1 ≤ (N+1)^{2(D+1)}`.
* `eventually_numbers`: for `0 < γ < α`, `α + γ < β`, `c > 0` and all large `N`, with
  `D = ⌊N^γ⌋`: `D ≥ 1`, `N^{−α} D ≤ 1/2`, and `(#wordSets + 1) e^{−c N^{β−α}} ≤ 1/10`
  (paper (iii) `τD = o(1)` and (iv) `D log N = o(τL)`).

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open Finset Filter Real

/-- The sets of at most `D` variables. -/
def wordSets (N D : ℕ) : Finset (Finset (Var N)) := Finset.univ.filter (·.card ≤ D)

lemma card_wordSets_le (N D : ℕ) (hN : 1 ≤ N) (hDN : D ≤ N) :
    (wordSets N D).card + 1 ≤ (N + 1) ^ (2 * (D + 1)) := by
  classical
  have hV : Fintype.card (Var N) = (N + 1) * N := by simp [Var]
  have hsub : wordSets N D ⊆ (range (D + 1)).biUnion fun h => powersetCard h univ := by
    intro T hT
    simp only [wordSets, mem_filter, mem_univ, true_and] at hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (by omega), mem_powersetCard.mpr
      ⟨subset_univ _, rfl⟩⟩
  have h1 : (wordSets N D).card ≤ ∑ h ∈ range (D + 1), ((N + 1) * N) ^ D := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun h hh => ?_))
    rw [card_powersetCard, card_univ, hV]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by positivity) ?_)
    simpa [Nat.lt_succ_iff] using hh
  rw [sum_const, card_range, smul_eq_mul] at h1
  have h2 : (N + 1) * N ≤ (N + 1) ^ 2 := by nlinarith
  have h3 : ((N + 1) * N) ^ D ≤ (N + 1) ^ (2 * D) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2 D
  have h4 : D + 2 ≤ (N + 1) ^ 2 := by nlinarith
  have h5 : 1 ≤ (N + 1) ^ (2 * D) := Nat.one_le_pow _ _ (by omega)
  calc (wordSets N D).card + 1 ≤ (D + 1) * (N + 1) ^ (2 * D) + (N + 1) ^ (2 * D) := by
        have := Nat.mul_le_mul_left (D + 1) h3; omega
    _ = (D + 2) * (N + 1) ^ (2 * D) := by ring
    _ ≤ (N + 1) ^ 2 * (N + 1) ^ (2 * D) := Nat.mul_le_mul_right _ h4
    _ = (N + 1) ^ (2 * (D + 1)) := by ring

lemma exp_half_lt : Real.exp (1 / 2) < 1.8 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

/-- **The asymptotics of paper §6.** -/
theorem eventually_numbers {γ α β c : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hγα : γ < α) (hβ : α + γ < β)
    (hc : 0 < c) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, 1 ≤ ⌊(N : ℝ) ^ γ⌋₊ ∧ (N : ℝ) ^ (-α) * ⌊(N : ℝ) ^ γ⌋₊ ≤ 1 / 2 ∧
      (((wordSets N ⌊(N : ℝ) ^ γ⌋₊).card : ℝ) + 1) * Real.exp (-c * (N : ℝ) ^ (β - α))
        ≤ 1 / 10 := by
  set ε := (β - α - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 ∨ 1 < ε := le_or_gt ε 1
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε0 one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  -- eventually `N^{γ−α} ≤ 1/2`
  have t1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(α - γ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun N : ℕ => (N : ℝ) ^ ε') atTop atTop :=
    (tendsto_rpow_atTop hε'0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (t1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (t2.eventually_ge_atTop ((8 / ε' + 3) / c))
  refine ⟨max 1 (max N₂ N₃), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hN2 : N₂ ≤ N := le_of_max_le_left (le_of_max_le_right hN)
  have hN3 : N₃ ≤ N := le_of_max_le_right (le_of_max_le_right hN)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set D := ⌊(N : ℝ) ^ γ⌋₊ with hD
  have hDle : (D : ℝ) ≤ (N : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hNγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hNr hγ.le
  have hD1 : 1 ≤ D := by rw [hD]; exact Nat.le_floor (by exact_mod_cast hNγ)
  have hDN : D ≤ N := by
    have : (N : ℝ) ^ γ ≤ N := by
      calc (N : ℝ) ^ γ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNr hγ1
        _ = N := Real.rpow_one _
    exact_mod_cast hDle.trans this
  refine ⟨hD1, ?_, ?_⟩
  · -- `N^{−α} D ≤ N^{−α} N^γ = N^{γ−α} ≤ 1/2`
    have h := hN₂ N hN2
    have : (N : ℝ) ^ (-α) * (N : ℝ) ^ γ = (N : ℝ) ^ (-(α - γ)) := by
      rw [← Real.rpow_add hN0]; ring_nf
    calc (N : ℝ) ^ (-α) * D ≤ (N : ℝ) ^ (-α) * (N : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left hDle (by positivity)
      _ = _ := this
      _ ≤ 1 / 2 := h.le
  · -- `#wordSets + 1 ≤ (N+1)^{2(D+1)} = exp(2(D+1) log(N+1))`
    have hW := card_wordSets_le N D hN1 hDN
    have hWr : ((wordSets N D).card : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ (2 * (D + 1)) := by
      exact_mod_cast hW
    have hlog0 : 0 < (N : ℝ) + 1 := by linarith
    have hpow : ((N : ℝ) + 1) ^ (2 * (D + 1)) =
        Real.exp ((2 * (D + 1) : ℕ) * Real.log ((N : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log hlog0]
    -- `log(N+1) ≤ 2 N^{ε'} / ε'`
    have hl1 : Real.log ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ ε' / ε' :=
      Real.log_le_rpow_div hlog0.le hε'0
    have hl2 : ((N : ℝ) + 1) ^ ε' ≤ 2 * (N : ℝ) ^ ε' := by
      calc ((N : ℝ) + 1) ^ ε' ≤ (2 * (N : ℝ)) ^ ε' :=
            Real.rpow_le_rpow hlog0.le (by linarith) hε'0.le
        _ = (2 : ℝ) ^ ε' * (N : ℝ) ^ ε' := Real.mul_rpow (by norm_num) hN0.le
        _ ≤ 2 * (N : ℝ) ^ ε' := by
          gcongr
          calc (2 : ℝ) ^ ε' ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hε'1
            _ = 2 := Real.rpow_one 2
    have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε' := Real.one_le_rpow hNr hε'0.le
    have hNγε : (1 : ℝ) ≤ (N : ℝ) ^ (γ + ε') := Real.one_le_rpow hNr (by linarith)
    have hsplit : (N : ℝ) ^ (γ + ε') = (N : ℝ) ^ γ * (N : ℝ) ^ ε' := Real.rpow_add hN0 _ _
    have hsplit2 : (N : ℝ) ^ (γ + 2 * ε') = (N : ℝ) ^ (γ + ε') * (N : ℝ) ^ ε' := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hβα : (N : ℝ) ^ (γ + 2 * ε') ≤ (N : ℝ) ^ (β - α) :=
      Real.rpow_le_rpow_of_exponent_le hNr (by
        have : ε' ≤ ε := min_le_left _ _
        linarith)
    have hc3 := hN₃ N hN3
    -- the exponent: `2(D+1) log(N+1) + 3 ≤ c N^{β−α}`
    have hexp : ((2 * (D + 1) : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) + 3 ≤
        c * (N : ℝ) ^ (β - α) := by
      have hD4 : ((2 * (D + 1) : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ γ := by
        push_cast
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
        linarith
      have hlogb : Real.log ((N : ℝ) + 1) ≤ 2 * (N : ℝ) ^ ε' / ε' := by
        calc _ ≤ ((N : ℝ) + 1) ^ ε' / ε' := hl1
          _ ≤ 2 * (N : ℝ) ^ ε' / ε' := by gcongr
      have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      have step1 : ((2 * (D + 1) : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) ≤
          4 * (N : ℝ) ^ γ * (2 * (N : ℝ) ^ ε' / ε') :=
        mul_le_mul hD4 hlogb hlog_nn (by positivity)
      have step2 : 4 * (N : ℝ) ^ γ * (2 * (N : ℝ) ^ ε' / ε') =
          8 / ε' * (N : ℝ) ^ (γ + ε') := by
        rw [hsplit]; field_simp; ring
      have step3 : (8 / ε' + 3) * (N : ℝ) ^ (γ + ε') ≤ c * (N : ℝ) ^ (γ + 2 * ε') := by
        rw [hsplit2]
        have : (8 / ε' + 3) ≤ c * (N : ℝ) ^ ε' := by
          rw [div_le_iff₀ hc] at hc3; linarith
        have h0 : 0 ≤ (N : ℝ) ^ (γ + ε') := by positivity
        nlinarith
      have step4 : c * (N : ℝ) ^ (γ + 2 * ε') ≤ c * (N : ℝ) ^ (β - α) :=
        mul_le_mul_of_nonneg_left hβα hc.le
      nlinarith
    have he3 : Real.exp (-3) ≤ 1 / 10 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 3) (by norm_num), h2]
      have h3 : (2.7 : ℝ) < Real.exp 1 := by linarith
      have h4 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
      norm_num at h4 ⊢; linarith
    calc (((wordSets N D).card : ℝ) + 1) * Real.exp (-c * (N : ℝ) ^ (β - α))
        ≤ ((N : ℝ) + 1) ^ (2 * (D + 1)) * Real.exp (-c * (N : ℝ) ^ (β - α)) :=
          mul_le_mul_of_nonneg_right hWr (Real.exp_pos _).le
      _ = Real.exp (((2 * (D + 1) : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) +
            -c * (N : ℝ) ^ (β - α)) := by rw [hpow, Real.exp_add]
      _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 10 := he3

end TheoremP
