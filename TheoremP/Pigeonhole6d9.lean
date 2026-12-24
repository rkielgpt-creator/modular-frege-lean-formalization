module

public import TheoremP.D9Causal
public import TheoremP.Causal.SizeConversion

@[expose] public section

/-!
# The 6d − 9 bound for written pigeonhole refutations

This is a single entry point for the proof on the original stopping rule.
TheoremP.D9Causal contains the continuation by team #626. The two statements
`php_log_6d9` and `php_size_6d9` eliminate the auxiliary parameter K and
use only the primality, depth and refutation hypotheses. The explicit
finite form is valid for every N. The exponential form supplies a positive
constant and a uniform threshold before the script is quantified.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open ModFrege

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

variable {p d N : ℕ} [Fact p.Prime]

/-- The coefficient at K = 2^162. Both subtractions are natural. -/
def writtenCoeff (p d : ℕ) : ℕ :=
  2^492 * p^2 * (d+1)^2 * (p-1)^(6*d-4)

lemma writtenCoeff_eq (p d : ℕ) (hd : 2 ≤ d) :
    writtenCoeff p d = A9 p d (2^162) := by
  have h := (explicit_costs p d 1 hd).1
  simp only [one_pow, mul_one] at h
  rw [h, writtenCoeff, show 6*d-4 = 5+(6*d-9) by omega, pow_add]
  ac_rfl

/-- Includes every subfamily of the functional formula. -/
theorem fphp_log_6d9 (hd : 2 ≤ d)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / (writtenCoeff p d : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) := by
  rw [writtenCoeff_eq p d hd]
  exact causal_fphp hd le_rfl (Nat.pow_le_pow_right (by decide) (by decide)) hF ref limit

/-- Ordinary unary PHP, N+1 pigeons into N holes. No auxiliary parameter. -/
theorem php_log_6d9 (hd : 2 ≤ d) {l : ModTree.Script p (Var N)}
    (ref : ModTree.Refutes (PHP N) l) (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / ((2^492 * p^2 * (d+1)^2 * (p-1)^(6*d-4) : ℕ) : ℝ)) ^
      (((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 < Real.logb 2 (ModTree.size l) :=
  fphp_log_6d9 hd (PHP_subset_FPHP N) ref limit

/-- Uniform in the choice of subfamily and script, with p and d fixed. -/
theorem fphp_size_6d9 (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : CNF (Var N), F ⊆ FPHP N →
      ∀ l : ModTree.Script p (Var N), ModTree.Refutes F l → ModTree.depth l ≤ d →
        (2 : ℝ) ^ (c * (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) := by
  let e := 6*d-9
  let A := writtenCoeff p d
  have he : 0 < e := by unfold e; omega
  have ha : 0 < A := by
    unfold A
    rw [writtenCoeff_eq p d hd]
    exact A9_pos p d (by positivity)
  refine ⟨(12 * (A : ℝ)^((e : ℝ)⁻¹))⁻¹, by positivity, A * 24^e, ?_⟩
  intro N hN F hF l ref limit
  exact written_size_conversion ha he hN (fphp_log_6d9 hd hF ref limit)

/-- Written size is at least 2^{Ω_{p,d}(N^{1/(6d-9)})}. -/
theorem php_size_6d9 (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ModTree.Script p (Var N),
      ModTree.Refutes (PHP N) l → ModTree.depth l ≤ d →
        (2 : ℝ) ^ (c * (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := fphp_size_6d9 p d hd
  exact ⟨c, hc, N₀, fun N hN => h N hN _ (PHP_subset_FPHP N)⟩

end TheoremP.Mobius.Stage
