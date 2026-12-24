module

public import TheoremP.PrimeEstimate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the finite moment bound with the explicit bound

The surplus loss 2B²/(τT) fits in E₁. The remaining τB/2 + 2B/T
fits in the first summand of E₂, since T ≥ 1. No part of E₀ is needed.
-/

noncomputable section
namespace TheoremP.PrimeTilt
open Real

def simpleFactor (T B s₀ τ : ℝ) : ℝ :=
  36 * T * Real.exp (-(T * τ^3) / 16 + τ * s₀ / 2 +
    2 * B^2 / (τ*T) + τ*B/2 + 2*B/T)

theorem simpleFactor_le {T B s₀ τ : ℝ} (hT : 1 ≤ T) (hB : 1 ≤ B) (hτ : 0 < τ) :
    simpleFactor T B s₀ τ ≤ factor T B s₀ τ := by
  have hT₀ : 0 < T := by linarith
  have hB₀ : 0 < B := by linarith
  have hlogT := Real.log_nonneg hT
  have hlogB := Real.log_nonneg hB
  have hc : 0 < cubeRoot T := Real.rpow_pos_of_pos hT₀ _
  have hε : 0 ≤ ε T := by unfold ε; positivity
  have hε' : 0 ≤ ε' T := by unfold ε'; positivity
  have h₀ : 0 ≤ E₀ T B := by unfold E₀; positivity
  have h₁ : 2 * B^2 / (τ*T) ≤ E₁ T B τ := by
    unfold E₁
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h₂ : τ * B / 2 + 2 * B / T ≤ E₂ T B τ := by
    have hroot : √T ≤ T := Real.sqrt_le_iff.mpr ⟨hT₀.le, by nlinarith⟩
    have hdiv : 2 * B / T ≤ 2 * B * (1 / √T) := by
      calc
        2 * B / T = 2 * B * (1 / T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (Real.sqrt_pos.2 hT₀) hroot) (by positivity)
    have hextra : 0 ≤ ε T * B * (12/5 + log T) := by positivity
    unfold E₂
    linarith only [hdiv, hextra, show 0 < τ * B by positivity,
      show 0 < B * (1 / √T) by positivity]
  have hp : 36 * T ≤ 454 * T * (1+B)^2 := by
    calc
      36 * T ≤ 454 * T := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)
  unfold simpleFactor factor
  exact mul_le_mul hp (Real.exp_le_exp.mpr (by linarith only [h₀, h₁, h₂]))
    (Real.exp_pos _).le (by positivity)

end TheoremP.PrimeTilt
