module

public import TheoremP.Unconditional

@[expose] public section

/-!
# Theorem P with the wider parameter range

The old declarations remain unchanged. The finite construction is the same as
in CapsProof and Evaluation. The needed comparison of exponents is
β − α < 1/2 − 3α, equivalently β < 1/2 − 2α.
-/

noncomputable section
namespace TheoremP
open ModFrege Classical Finset

/-- The stronger tilted mass estimate. Only the upper bound on β changes. -/
def PlancherelPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ α β : ℝ), 0 < γ → γ < α → α + γ < β → β < 1/2 - 2 * α →
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let D := ⌊(N : ℝ) ^ γ⌋₊
      let τ := (N : ℝ) ^ (-α)
      let L := ⌈(N : ℝ) ^ β⌉₊
      let B := p ^ Nat.find (⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩ : ∃ k, L + D < p ^ k)
      ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧
        ∑ j ∈ Finset.range (n + 1), Real.exp (-τ * j) * ((h n B j : ℝ) - hGood n B (2 * (B - 1)) j)
          ≤ Real.exp (-c * (N : ℝ) ^ (1/2 - 3 * α)) *
            ∑ j ∈ Finset.range (n + 1), Real.exp (-τ * j) * (h n B j : ℝ)

/-- The corresponding caps with the same error exponent β−α. -/
def CapsPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ α β : ℝ), 0 < γ → γ < α → α + γ < β → β < 1/2 - 2 * α →
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let D := ⌊(N : ℝ) ^ γ⌋₊
      let τ := (N : ℝ) ^ (-α)
      let L := ⌈(N : ℝ) ^ β⌉₊
      let B := capB p L D
      let δ := Real.exp (-c * (N : ℝ) ^ (β - α))
      ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧ ∃ K : ℕ, K + D ≤ n ∧
        (∀ k ≤ n, Real.exp (-τ * k) * HH n B k ≤ Real.exp (-τ * K) * HH n B K) ∧
        (∀ s, K ≤ s → s ≤ K + D →
          (HH n B s : ℝ) - δ * HH n B K ≤ qDim p (n + B) n s (K + D) ∧
          (kerDim p (n + B) n s (K + D) : ℝ) ≤ δ * HH n B K) ∧
        (qDim p (n + B) n (K + D) (K + D) : ℝ) ≤ Real.exp (τ * D) * HH n B K

/-- Adapted from `caps_of_cited`. The existing finite argument receives the
proved original inputs. The stronger mass bound is supplied separately. -/
theorem capsPrime_of_plancherelPrime (H : PlancherelPrime) : CapsPrime := by
  intro p _ γ α β hγ h1 h2 h3
  obtain ⟨c, hc, N₀, hN₀⟩ := H p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  obtain ⟨N₂, hN₂⟩ := eventually_caps (κ' := β - α) (κ := 1/2 - 3 * α) (by linarith)
    (by linarith) hc
  refine ⟨1/2, by norm_num, max N₀ (max N₁ N₂), fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_of_max_le_left hN
  obtain ⟨hD1, hτD, -⟩ := hN₁ N (le_of_max_le_left (le_of_max_le_right hN))
  obtain ⟨hX2, hbig⟩ := hN₂ N (le_of_max_le_right (le_of_max_le_right hN))
  have hpl := hN₀ N hNN₀
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hγ.ne'] at hD1
      simp at hD1
    · exact h
  dsimp only at hpl ⊢
  unfold capB
  set D := ⌊(N : ℝ) ^ γ⌋₊ with hD
  set L := ⌈(N : ℝ) ^ β⌉₊ with hL
  set τ := (N : ℝ) ^ (-α) with hτ
  have hex : ∃ k, L + D < p ^ k := ⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  set a := Nat.find hex with ha_def
  have haspec : L + D < p ^ a := Nat.find_spec hex
  have ha : 1 ≤ a := by
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    rw [this, pow_zero] at haspec; omega
  obtain ⟨n, hn1, hn2, hpl⟩ := hpl
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  set ε := Real.exp (-c * (N : ℝ) ^ (1/2 - 3 * α)) with hε
  set X := (N : ℝ) ^ (β - α) with hXdef
  -- `τL ≥ N^{β−α}`
  have hτL : X ≤ τ * L := by
    have hLge : (N : ℝ) ^ β ≤ L := Nat.le_ceil _
    calc X = (N : ℝ) ^ (-α) * (N : ℝ) ^ β := by rw [hXdef, ← Real.rpow_add hN0]; ring_nf
      _ ≤ τ * L := mul_le_mul_of_nonneg_left hLge (by positivity)
  have heL : Real.exp (-τ * L) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
  -- `(n+1) e^{τD} ε ≤ e^{−X}`
  have hn : (n : ℝ) + 1 ≤ N + 1 := by
    have : n ≤ N := by omega
    exact_mod_cast Nat.add_le_add_right this 1
  have heD : Real.exp (τ * D) ≤ 2 := by
    have := Real.exp_le_exp.mpr hτD
    have := exp_half_lt
    rw [hτ]; linarith
  have hbig' : 2 * ((N : ℝ) + 1) * ε ≤ Real.exp (-X) := by
    have : Real.exp (c * (N : ℝ) ^ (1/2 - 3 * α) - X) * ε = Real.exp (-X) := by
      rw [hε, ← Real.exp_add]; ring_nf
    rw [← this]
    exact mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
  have hmid : ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤ Real.exp (-X) := by
    have hε0 : 0 ≤ ε := (Real.exp_pos _).le
    have : ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤ ((N : ℝ) + 1) * 2 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      exact mul_le_mul hn heD (Real.exp_pos _).le (by positivity)
    linarith
  -- `δ_fin ≤ 2e^{−X} ≤ e^{−X/2}`
  have hδ : Real.exp (-τ * L) + ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤
      Real.exp (-(1/2) * X) := by
    have e2 : 2 * Real.exp (-X) ≤ Real.exp (-(1/2) * X) := by
      have : Real.exp (-(1/2) * X) = Real.exp (X / 2) * Real.exp (-X) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have := Real.add_one_le_exp (X / 2); linarith
    linarith
  have hsmall : ((n : ℝ) + 1) * ε + Real.exp (-τ * L) < 1 := by
    have h1' : ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) * Real.exp (τ * D) * ε := by
      have : 1 ≤ Real.exp (τ * D) := Real.one_le_exp (by positivity)
      have : 0 ≤ ((n : ℝ) + 1) * ε := by positivity
      nlinarith
    have : Real.exp (-(1/2) * X) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  obtain ⟨K, hKD, harg, hs, hQ⟩ := caps_finite citedInputs_holds p n a D L ha τ ε hτ0 (Real.exp_pos _).le
    (by omega) (by omega) hpl hsmall
  refine ⟨n, hn1, hn2, K, hKD, harg, fun s h1 h2 => ?_, hQ⟩
  obtain ⟨hs1, hs2⟩ := hs s h1 h2
  have hHH : (0 : ℝ) ≤ HH n (p ^ a) K := Nat.cast_nonneg _
  have hm : (Real.exp (-τ * L) + ((n : ℝ) + 1) * Real.exp (τ * D) * ε) * HH n (p ^ a) K ≤
      Real.exp (-(1/2) * X) * HH n (p ^ a) K := mul_le_mul_of_nonneg_right hδ hHH
  constructor <;> linarith

/-- Fixing α = 1/8 leaves a nonempty interval for β precisely when γ < 1/8. -/
theorem evaluationPrime_of_plancherelPrime (H : PlancherelPrime) (p : ℕ) [Fact p.Prime] (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1/8) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Nonempty (PHPEval p N ⌊(N : ℝ) ^ γ⌋₊) := by
  let α : ℝ := 1/8
  let β : ℝ := 3/16 + γ/2
  have h1 : γ < α := hγ'
  have h2 : α + γ < β := by unfold α β; linarith only [hγ']
  have h3 : β < 1/2 - 2 * α := by unfold α β; linarith only [hγ']
  obtain ⟨c, hc, N₀, hN₀⟩ := capsPrime_of_plancherelPrime H p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  obtain ⟨hD1, hτD, hWδ⟩ := hN₁ N (le_of_max_le_right hN)
  have hcap := hN₀ N (le_of_max_le_left hN)
  dsimp only at hcap
  have hB : 1 ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ :=
    Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  generalize capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ = B at hcap hB
  obtain ⟨n, hn1, hn2, K, hKD, -, hs, hQ⟩ := hcap
  have hHpos : (1 : ℝ) ≤ HH n B K := by exact_mod_cast one_le_HH n B K
  refine core p hB hD1 (by omega)
    (Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K) (fun s hs1 hs2 => (hs s hs1 hs2).2) ?_ ?_
  · have hK := (hs K le_rfl (by omega)).1
    have he : Real.exp ((N : ℝ) ^ (-α) * ⌊(N : ℝ) ^ γ⌋₊) < 1.8 :=
      (Real.exp_le_exp.mpr hτD).trans_lt exp_half_lt
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    nlinarith
  · have hK := (hs K le_rfl (by omega)).1
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    nlinarith

-- Legacy alternate theorem omitted from the endpoint-specific independent port.
















end TheoremP
