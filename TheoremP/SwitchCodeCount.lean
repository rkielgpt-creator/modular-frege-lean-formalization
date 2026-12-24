module

public import TheoremP.SwitchCount

@[expose] public section

/-!
# Counting by an injective code (interface for item 2 of the unrestricted 6d−9 port list)

`SwitchCount.derivative_count` proves its bound by an injective code into
`(bin k q j).sigma (fun w => bins (w.filter bit).length)` and `bin_bound`.  The count of
`DeferredActivation.md` uses a different decoder but ends the same way.  This file states
that last step on its own, for any family and any code:

* `card_le_of_code`: a family with an injective code into the words of `bin k q j` paired
  with an element of `bins a`, `a` the number of set bits of the word, has at most
  `N * (8 * (k * A + q)) ^ j` elements, when `|bins a| ≤ N * A ^ a`.
* `weighted_le_of_code`: the same after weighting by `w ^ j`, if `8 * (k * A + q) * w ≤ r`.

Not here: the decoder of the deferred-activation tree, which is the content of item 2.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Switch.DNF
open Classical
open Finset

variable {k q j : ℕ} {A : ℝ}

/-- Counting by an injective code. -/
theorem card_le_of_code {β γ : Type} {N : ℝ} (pairs : Finset γ) (bins : ℕ → Finset β)
    (enc : γ → (Σ _ : List (Option Mark), β)) (hinj : Set.InjOn enc ↑pairs)
    (hmem : ∀ x ∈ pairs, enc x ∈ (bin k q j).sigma (fun w => bins (w.filter bit).length))
    (hc : ∀ a, ((bins a).card : ℝ) ≤ N*A^a) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 < 2*((k:ℝ)*A+q)) :
    (pairs.card : ℝ) ≤ N*(8*((k:ℝ)*A+q))^j := by
  have h1 : pairs.card ≤ ((bin k q j).sigma (fun w => bins (w.filter bit).length)).card :=
    card_le_card_of_injOn enc hmem hinj
  exact (Nat.cast_le.mpr h1).trans (bin_bound bins hc hn ha hb)

/-- The weighted form. -/
theorem weighted_le_of_code {β γ : Type} {N w r : ℝ} (pairs : Finset γ) (bins : ℕ → Finset β)
    (enc : γ → (Σ _ : List (Option Mark), β)) (hinj : Set.InjOn enc ↑pairs)
    (hmem : ∀ x ∈ pairs, enc x ∈ (bin k q j).sigma (fun w => bins (w.filter bit).length))
    (hc : ∀ a, ((bins a).card : ℝ) ≤ N*A^a) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 < 2*((k:ℝ)*A+q)) (hw : 0 ≤ w) (hr : 8*((k:ℝ)*A+q)*w ≤ r) :
    (pairs.card : ℝ) * w^j ≤ N * r^j := by
  have hs := card_le_of_code pairs bins enc hinj hmem hc hn ha hb
  refine (mul_le_mul_of_nonneg_right hs (pow_nonneg hw j)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr j) hn

end TheoremP.Switch.DNF
