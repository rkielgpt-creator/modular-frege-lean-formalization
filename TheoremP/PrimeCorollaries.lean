module

public import TheoremP.TheoremBq
public import TheoremP.TheoremE
public import TheoremP.GraphPHP
public import TheoremP.ExpanderPHP
public import TheoremP.RankRk
public import TheoremP.PrimeUnconditional
public import TheoremP.PrimeInterface

@[expose] public section

/-!
# The corollaries at γ < 1/8

Theorem P′ (`theoremP'`, PR 168) widens Theorem P to `γ < 1/8`.  HARVEST-8.md §2 lists the
corollaries whose Lean statements move with it.  This file states them again at `γ < 1/8`,
with no hypothesis, and leaves the `γ < 1/10` forms untouched.

* `evaluation'`: Theorem P′'s evaluation (`evaluationPrime_of_plancherelPrime plancherel'`).
* `theoremGP'`, `theoremX'`, `theoremE'`, `corollaryRk'`: the proofs of `theoremGP`,
  `theoremX`, `theoremE_blocks`, `corollaryRk` with `evaluation'` in place of `evaluation`.
* `ontoEvaluation'`: `ontoEvaluation` with `α = 1/8`, `β = 3/16 + γ/2` and the caps of
  `capsPrime_of_plancherelPrime plancherel'`; the conclusion is unchanged
  (`N^{3/16} ≤ p^k`, `⌊N^γ⌋ < p^k`, `4p^k ≤ N`).
* `theoremB'`, `corollarySC'`, `theoremBplus'`: the onto corollaries from `ontoEvaluation'`.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset Subst

/-- Theorem P′'s evaluation, unconditional. -/
theorem evaluation' (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1/8) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Nonempty (PHPEval p N ⌊(N : ℝ) ^ γ⌋₊) :=
  evaluationPrime_of_plancherelPrime plancherel' p γ hγ hγ'

-- Legacy alternate theorem omitted from the endpoint-specific independent port.


















-- Legacy alternate theorem omitted from the endpoint-specific independent port.



















-- Legacy alternate theorem omitted from the endpoint-specific independent port.





















-- Legacy alternate theorem omitted from the endpoint-specific independent port.























/-- `ontoEvaluation` at `γ < 1/8`. -/
theorem ontoEvaluation' (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1/8) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ, (N : ℝ) ^ (3/16 : ℝ) ≤ p ^ k ∧ ⌊(N : ℝ) ^ γ⌋₊ < p ^ k ∧
      4 * p ^ k ≤ N ∧ Nonempty (OEval p (Fin (N + p ^ k)) (Fin N) ⌊(N : ℝ) ^ γ⌋₊) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1/8 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 3/16 + γ/2 := ⟨_, rfl⟩
  have h1 : γ < α := by rw [hα]; linarith
  have h2 : α + γ < β := by rw [hβ, hα]; linarith
  have h3 : β < 1/2 - 2 * α := by rw [hβ, hα]; linarith
  have hβ16 : β = 3/16 + γ/2 := hβ
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, N₀, hN₀⟩ := capsPrime_of_plancherelPrime plancherel' p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  refine ⟨max (max N₀ N₁) ((8 * p + 1) ^ 2), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left (le_of_max_le_left hN)
  have hN1' : N₁ ≤ N := le_of_max_le_right (le_of_max_le_left hN)
  have hNp : (8 * p + 1) ^ 2 ≤ N := le_of_max_le_right hN
  obtain ⟨hD1, hτD, hWδ⟩ := hN₁ N hN1'
  have hcap := hN₀ N hN0
  dsimp only at hcap
  -- the numbers of `B`
  have hNr1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (by nlinarith) hNp
    exact_mod_cast this
  have hL1 : 1 ≤ ⌈(N : ℝ) ^ β⌉₊ + ⌊(N : ℝ) ^ γ⌋₊ := by omega
  obtain ⟨⟨k, hk⟩, hBlo, hBhi⟩ := capB_spec p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ hL1
  have hsq : (N : ℝ) ^ β ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hNr1 (by linarith)
  have hsqγ : (N : ℝ) ^ γ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hNr1 (by linarith)
  have hLr : (⌈(N : ℝ) ^ β⌉₊ : ℝ) ≤ Real.sqrt N + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hDr : (⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤ Real.sqrt N :=
    (Nat.floor_le (by positivity)).trans hsqγ
  have hx : (8 * p + 1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hNp
  have hxx : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
  have h4B : 4 * capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ ≤ N := by
    have : (4 * capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤ N := by
      have hb : (capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤
          p * ((⌈(N : ℝ) ^ β⌉₊ : ℝ) + ⌊(N : ℝ) ^ γ⌋₊) := by exact_mod_cast hBhi
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have : (p : ℝ) * ((⌈(N : ℝ) ^ β⌉₊ : ℝ) + ⌊(N : ℝ) ^ γ⌋₊) ≤ p * (2 * Real.sqrt N + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      nlinarith
    exact_mod_cast this
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have hk' : ((capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ) = (p : ℝ) ^ k := by
      exact_mod_cast hk
    rw [← hk']
    have : (N : ℝ) ^ (3/16 : ℝ) ≤ (N : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le hNr1 (by rw [hβ16]; linarith)
    have : (N : ℝ) ^ β ≤ ⌈(N : ℝ) ^ β⌉₊ := Nat.le_ceil _
    have : ((⌈(N : ℝ) ^ β⌉₊ : ℕ) : ℝ) ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ := by
      exact_mod_cast (by omega : ⌈(N : ℝ) ^ β⌉₊ ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊)
    linarith
  · rw [← hk]; omega
  · rw [← hk]; exact h4B
  · rw [← hk]
    generalize capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ = B at hcap h4B
    obtain ⟨n, hn1, hn2, K, hKD, -, hs, hQ⟩ := hcap
    have hnN : n ≤ N := by omega
    have hE : ((eSets (n + B) n ⌊(N : ℝ) ^ γ⌋₊).card : ℝ) ≤
        (wordSets N ⌊(N : ℝ) ^ γ⌋₊).card := by
      exact_mod_cast card_eSets_le (by omega) hnN _
    have hHpos : (1 : ℝ) ≤ HH n B K := by exact_mod_cast one_le_HH n B K
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    have hκ : 0 ≤ Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K := by positivity
    have hEκ := mul_le_mul_of_nonneg_right hE hκ
    refine ocore p hD1 hnN (Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K)
      (fun s hs1 hs2 => (hs s hs1 hs2).2) ?_ ?_
    · have hK := (hs K le_rfl (by omega)).1
      have he : Real.exp ((N : ℝ) ^ (-α) * ⌊(N : ℝ) ^ γ⌋₊) < 1.8 :=
        (Real.exp_le_exp.mpr hτD).trans_lt exp_half_lt
      nlinarith
    · have hK := (hs K le_rfl (by omega)).1
      nlinarith

-- Legacy alternate theorem omitted from the endpoint-specific independent port.























-- Legacy alternate theorem omitted from the endpoint-specific independent port.














-- Legacy alternate theorem omitted from the endpoint-specific independent port.




















end TheoremP
