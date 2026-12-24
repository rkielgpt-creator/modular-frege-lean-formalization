module

public import TheoremP.SamplingFour

@[expose] public section

/-!
# The saturation test and the fourth sampling property (MixedSwitching §Saturation)

On a sample `V` that is not `rowBad` (fourth sampling property, rows):

* `saturated_frees`: a row whose original degree in a union `G ∈ 𝒰` is at least `|Y|/8` keeps
  at least `n/16` neighbours in `V` after any `W` with `|W| ≤ 3n/64` is removed.  This is the
  "frees at least n/16 exclusion edges" of an exceptional query.
* `unsaturated_low`: a row whose original degree is below `|Y|/8` has fewer than `n/4`
  neighbours in `V`.

The column statements are the same with `colBad`.  Not here: that the removed vertices number
at most `3n/64` on the tree's board (the note's `O(k)`), and that the exclusion list
restricted to the free board is a union in `𝒰`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical

variable {α β : Type} [DecidableEq α] [DecidableEq β]

lemma row_close {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {n : ℕ}
    {V : Finset β} (hgood : ¬ rowBad 𝒰 X Y n V) {x : α} (hx : x ∈ X)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) :
    |((V ∩ nbr G x Y).card : ℝ) - ((n:ℝ)/Y.card) * (nbr G x Y).card| < (n:ℝ)/64 := by
  by_contra h
  exact hgood ⟨x, hx, G, hG, not_lt.mp h⟩

/-- **An exceptional query frees at least `n/16` exclusion edges.** -/
theorem saturated_frees {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {n : ℕ}
    {V : Finset β} (hgood : ¬ rowBad 𝒰 X Y n V) {x : α} (hx : x ∈ X)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) (hY : 0 < Y.card)
    (hsat : (Y.card:ℝ)/8 ≤ (nbr G x Y).card) (W : Finset β)
    (hW : (W.card:ℝ) ≤ 3*(n:ℝ)/64) :
    (n:ℝ)/16 ≤ (((V \ W) ∩ nbr G x Y).card : ℝ) := by
  have hc := abs_lt.mp (row_close hgood hx hG)
  have YR : (0:ℝ) < Y.card := by exact_mod_cast hY
  have h1 : (n:ℝ)/8 ≤ ((n:ℝ)/Y.card) * (nbr G x Y).card := by
    have := mul_le_mul_of_nonneg_left hsat (show (0:ℝ) ≤ (n:ℝ)/Y.card by positivity)
    have e : ((n:ℝ)/Y.card) * ((Y.card:ℝ)/8) = (n:ℝ)/8 := by field_simp
    linarith
  have h2 : (V ∩ nbr G x Y).card ≤ ((V \ W) ∩ nbr G x Y).card + W.card := by
    have hsub : V ∩ nbr G x Y ⊆ ((V \ W) ∩ nbr G x Y) ∪ W := by
      intro y hy
      rw [mem_inter] at hy
      by_cases hw : y ∈ W
      · exact mem_union_right _ hw
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy.1, hw⟩, hy.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have h2R : ((V ∩ nbr G x Y).card : ℝ) ≤ (((V \ W) ∩ nbr G x Y).card : ℝ) + W.card := by
    exact_mod_cast h2
  linarith [hc.1]

/-- **A vertex failing the saturation test has fewer than `n/4` neighbours in the sample.** -/
theorem unsaturated_low {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {n : ℕ}
    {V : Finset β} (hgood : ¬ rowBad 𝒰 X Y n V) {x : α} (hx : x ∈ X)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) (hY : 0 < Y.card) (hn : 0 < n)
    (hlow : ((nbr G x Y).card : ℝ) < (Y.card:ℝ)/8) :
    ((V ∩ nbr G x Y).card : ℝ) < (n:ℝ)/4 := by
  have hc := abs_lt.mp (row_close hgood hx hG)
  have YR : (0:ℝ) < Y.card := by exact_mod_cast hY
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ((n:ℝ)/Y.card) * (nbr G x Y).card < (n:ℝ)/8 := by
    have := mul_lt_mul_of_pos_left hlow (show (0:ℝ) < (n:ℝ)/Y.card by positivity)
    have e : ((n:ℝ)/Y.card) * ((Y.card:ℝ)/8) = (n:ℝ)/8 := by field_simp
    linarith
  linarith [hc.2]

end TheoremP.Light
