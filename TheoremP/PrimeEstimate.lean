module

public import TheoremP.Cited

@[expose] public section

/-!
# Statement of the explicit Plancherel′ estimate

The scale is √(N/2). The powers T^(-2/3), B^(3/2) and T^(-1/2) are
written using the cube root and square roots, with positive denominators
in the range in which the theorem is used.
-/

noncomputable section
namespace TheoremP
open Real

namespace PrimeTilt

def cubeRoot (T : ℝ) : ℝ := T ^ (1/3 : ℝ)

def m₀ (T : ℝ) : ℕ := ⌈(9 * log T) ^ (2/3 : ℝ) * cubeRoot T⌉₊

def ε (T : ℝ) : ℝ := 39/100 * ((m₀ T : ℝ) + 3) / (cubeRoot T)^2 + 5 / T^2

def ε' (T : ℝ) : ℝ := ε T + (39/100) / (cubeRoot T)^2

def E₀ (T B : ℝ) : ℝ :=
  ε' T * B * (3/2 + log B) + 39/10 * B * (√B / √T)

def E₁ (T B τ : ℝ) : ℝ := (5 + log T)^2 * B^2 / (τ * T)

def E₂ (T B τ : ℝ) : ℝ :=
  39/10 * B * (τ + 1 / √T) + ε T * B * (12/5 + log T)

def factor (T B s₀ τ : ℝ) : ℝ :=
  454 * T * (1 + B)^2 *
    exp (-(T * τ^3) / 16 + τ * s₀ / 2 + E₀ T B + E₁ T B τ + E₂ T B τ)

end PrimeTilt

/-- The explicit estimate, before choosing the tilt or the board surplus. -/
def PlancherelPrimeExplicit : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (B s₀ : ℕ) (τ : ℝ),
    let T := √((N : ℝ) / 2)
    1 ≤ B → 0 < τ → τ ≤ 1/5 → 20 * log T ≤ T * τ^3 →
    (B : ℝ) ≤ τ * T / (16 * log T) →
    ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧
      ∑ j ∈ Finset.range (n + 1), exp (-τ * j) * ((h n B j : ℝ) - hGood n B s₀ j)
        ≤ PrimeTilt.factor T B s₀ τ *
          ∑ j ∈ Finset.range (n + 1), exp (-τ * j) * (h n B j : ℝ)

end TheoremP
