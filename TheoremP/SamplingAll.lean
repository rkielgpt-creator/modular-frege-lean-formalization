module

public import TheoremP.SamplingClasses

@[expose] public section

/-!
# The sampling properties together (item 1 of the unrestricted 6d−9 port list, assembly)

One probability bound for the union of the four bad events of `AdaptiveSharp.md`,
"Sampling", on a uniform pair `(U, V)` of an `a`-subset of the rows `X` and an `n`-subset of
the columns `Y`, and the existence of a pair where none of them happens.

* `SampleBad`: the union of the bad events (row sides of properties 1 and 2, property 3 for
  the low parts `L i`, property 4 on both sides).
* `sample_bad_prob`: `P(SampleBad) ≤ B₁ + B₂ + B₃ + B₄` with the four explicit bounds.
* `sample_good`: if that sum is below one, some pair `(U, V)` avoids every bad event.

The column sides of properties 1 and 2 are the same statements for the transposed edge sets;
add them by a second application.  Not here: the evaluation of the four bounds at the
note's parameters in one line (the separate numerical lemmas are `heavy_numeric`,
`heavy_degree_numeric`, `small_tail`, `four_numeric`).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light.Classes
open TheoremP.Light Finset Real Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

/-- The union of the bad events. -/
def SampleBad (I : Finset ι) (J L : ι → Finset (α × β)) (𝒰 : Finset (Finset (α × β)))
    (X : Finset α) (Y : Finset β) (θ u u₃ : ℝ) (a n : ℕ) (q : Finset α × Finset β) : Prop :=
  (∃ i ∈ I, u ≤ ((q.1 ∩ heavy (J i) X Y θ).card : ℝ)) ∨
  (∃ i ∈ I, ∃ x ∈ heavy (J i) X Y θ,
    4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((q.2 ∩ nbr (J i) x Y).card : ℝ)) ∨
  (∃ i ∈ I, u₃ ≤ ((L i ∩ q.1 ×ˢ q.2).card : ℝ)) ∨
  (colBad 𝒰 X Y a q.1 ∨ rowBad 𝒰 X Y n q.2)

/-- **The four sampling properties, one bound.** -/
theorem sample_bad_prob (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {a n : ℕ}
    (ha : a ≤ X.card) (hn : n ≤ Y.card) (hn0 : 0 < n)
    {θ u ν A ν₁ u₁ ν₂ ν₃ u₃ : ℝ} (hθ : 0 ≤ θ)
    -- property 1
    (hν : ∀ i ∈ I, ((a:ℝ)/X.card) * (heavy (J i) X Y θ).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u)
    -- property 3
    (hA : 0 < A) (hrow : ∀ i ∈ I, ∀ x ∈ X, ((nbr (L i) x Y).card : ℝ) ≤ A)
    (hν₁ : ∀ i ∈ I, ((a:ℝ)/X.card) * (L i ∩ X ×ˢ Y).card ≤ ν₁) (h1p : 0 < ν₁) (h1u : ν₁ ≤ u₁)
    (hν₂ : ∀ i ∈ I, ∀ y ∈ Y, ((a:ℝ)/X.card) * (nbc (L i) y X).card ≤ ν₂) (h2p : 0 < ν₂)
    (hν₃ : ((n:ℝ)/Y.card) * u₁ ≤ ν₃) (h3p : 0 < ν₃) (h3u : ν₃ ≤ u₃) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n) (SampleBad I J L 𝒰 X Y θ u u₃ a n) ≤
      I.card * (exp 1*ν/u)^u +
      I.card * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * θ))) +
      I.card * (((exp 1*ν₁/u₁)^(u₁/A) + Y.card * (exp 1/4)^(4*ν₂)) +
        (exp 1*ν₃/u₃)^(u₃/(4*ν₂))) +
      (Y.card * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) +
        X.card * (𝒰.card * (2 * exp (-(n:ℝ)/2^15)))) := by
  have hY : (0:ℝ) < (Y.powersetCard n).card := pop_pos hn
  have hX : (0:ℝ) < (X.powersetCard a).card := pop_pos ha
  unfold SampleBad
  refine (prob_or _ _ _).trans ?_
  have h1 : prob (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => ∃ i ∈ I, u ≤ ((q.1 ∩ heavy (J i) X Y θ).card : ℝ)) ≤
      I.card * (exp 1*ν/u)^u := by
    rw [prob_const _ _ hY (fun U => ∃ i ∈ I, u ≤ ((U ∩ heavy (J i) X Y θ).card : ℝ))]
    exact heavy_sampled I J X Y θ ha hν hp hu
  have h2 : prob (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => ∃ i ∈ I, ∃ x ∈ heavy (J i) X Y θ,
        4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((q.2 ∩ nbr (J i) x Y).card : ℝ)) ≤
      I.card * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * θ))) := by
    rw [prob_flip]
    have := prob_const (Y.powersetCard n) (X.powersetCard a) hX
      (fun V => ∃ i ∈ I, ∃ x ∈ heavy (J i) X Y θ,
        4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((V ∩ nbr (J i) x Y).card : ℝ))
    rw [this]
    exact heavy_degree I J X Y hθ hn hn0
  have h3 : prob (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => ∃ i ∈ I, u₃ ≤ ((L i ∩ q.1 ×ˢ q.2).card : ℝ)) ≤
      I.card * (((exp 1*ν₁/u₁)^(u₁/A) + Y.card * (exp 1/4)^(4*ν₂)) +
        (exp 1*ν₃/u₃)^(u₃/(4*ν₂))) := by
    refine (prob_union _ I _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => low_edges (L i) X Y ha hn hA (hrow i hi) (hν₁ i hi) h1p h1u
      (hν₂ i hi) h2p hν₃ h3p h3u
  have h4 := density_both 𝒰 X Y ha hn
  have hrest := (prob_or (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => ∃ i ∈ I, ∃ x ∈ heavy (J i) X Y θ,
        4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((q.2 ∩ nbr (J i) x Y).card : ℝ))
      (fun q => (∃ i ∈ I, u₃ ≤ ((L i ∩ q.1 ×ˢ q.2).card : ℝ)) ∨
        (colBad 𝒰 X Y a q.1 ∨ rowBad 𝒰 X Y n q.2)))
  have hrest2 := (prob_or (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => ∃ i ∈ I, u₃ ≤ ((L i ∩ q.1 ×ˢ q.2).card : ℝ))
      (fun q => colBad 𝒰 X Y a q.1 ∨ rowBad 𝒰 X Y n q.2))
  linarith

/-- **A good sample exists** when the bound is below one. -/
theorem sample_good (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {a n : ℕ}
    (ha : a ≤ X.card) (hn : n ≤ Y.card) (hn0 : 0 < n)
    {θ u ν A ν₁ u₁ ν₂ ν₃ u₃ : ℝ} (hθ : 0 ≤ θ)
    (hν : ∀ i ∈ I, ((a:ℝ)/X.card) * (heavy (J i) X Y θ).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u)
    (hA : 0 < A) (hrow : ∀ i ∈ I, ∀ x ∈ X, ((nbr (L i) x Y).card : ℝ) ≤ A)
    (hν₁ : ∀ i ∈ I, ((a:ℝ)/X.card) * (L i ∩ X ×ˢ Y).card ≤ ν₁) (h1p : 0 < ν₁) (h1u : ν₁ ≤ u₁)
    (hν₂ : ∀ i ∈ I, ∀ y ∈ Y, ((a:ℝ)/X.card) * (nbc (L i) y X).card ≤ ν₂) (h2p : 0 < ν₂)
    (hν₃ : ((n:ℝ)/Y.card) * u₁ ≤ ν₃) (h3p : 0 < ν₃) (h3u : ν₃ ≤ u₃)
    (hsmall : I.card * (exp 1*ν/u)^u +
      I.card * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * θ))) +
      I.card * (((exp 1*ν₁/u₁)^(u₁/A) + Y.card * (exp 1/4)^(4*ν₂)) +
        (exp 1*ν₃/u₃)^(u₃/(4*ν₂))) +
      (Y.card * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) +
        X.card * (𝒰.card * (2 * exp (-(n:ℝ)/2^15)))) < 1) :
    ∃ U V, U ⊆ X ∧ U.card = a ∧ V ⊆ Y ∧ V.card = n ∧
      ¬ SampleBad I J L 𝒰 X Y θ u u₃ a n (U, V) := by
  have hne : (X.powersetCard a ×ˢ Y.powersetCard n).Nonempty := by
    rw [nonempty_product]
    exact ⟨powersetCard_nonempty.mpr ha, powersetCard_nonempty.mpr hn⟩
  obtain ⟨q, hq, hgood⟩ := exists_good hne
    (lt_of_le_of_lt (sample_bad_prob I J L 𝒰 X Y ha hn hn0 hθ hν hp hu hA hrow hν₁ h1p h1u
      hν₂ h2p hν₃ h3p h3u) hsmall)
  rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
  exact ⟨q.1, q.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2, hgood⟩

end TheoremP.Light.Classes
