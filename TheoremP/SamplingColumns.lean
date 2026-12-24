module

public import TheoremP.SamplingAll

@[expose] public section

/-!
# Column sides of the first two sampling properties, and the two-sided assembly

The column statements are the row statements for the transposed edge set `tr J`.

* `tr`, `nbr_tr`, `heavyCol`, `mem_heavyCol`.
* `heavy_sampled_col`, `heavy_degree_col`: properties 1 and 2 for columns.
* `ColBad`, `col_bad_prob`: the two column events on a uniform pair of subsets.
* `sample_good_two`: rows and columns together, a good pair of subsets exists.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light.Classes
open TheoremP.Light Finset Real Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

/-- The transposed edge set. -/
def tr (J : Finset (α × β)) : Finset (β × α) := J.map (Equiv.prodComm α β).toEmbedding

lemma mem_tr {J : Finset (α × β)} {x : α} {y : β} : (y, x) ∈ tr J ↔ (x, y) ∈ J := by
  unfold tr
  rw [mem_map_equiv]
  rfl

lemma nbr_tr (J : Finset (α × β)) (y : β) (X : Finset α) : nbr (tr J) y X = nbc J y X := by
  unfold nbr nbc
  exact filter_congr fun x _ => mem_tr

/-- The heavy columns. -/
def heavyCol (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset β :=
  heavy (tr J) Y X θ

/-- **First property, column side.** -/
theorem heavy_sampled_col (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α)
    (Y : Finset β) (θ : ℝ) {n : ℕ} (hn : n ≤ Y.card) {u ν : ℝ}
    (hν : ∀ i ∈ I, ((n:ℝ)/Y.card) * (heavyCol (J i) X Y θ).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (Y.powersetCard n)
        (fun V => ∃ i ∈ I, u ≤ ((V ∩ heavyCol (J i) X Y θ).card : ℝ)) ≤
      I.card * (exp 1*ν/u)^u :=
  heavy_sampled I (fun i => tr (J i)) Y X θ hn hν hp hu

/-- **Second property, column side.** -/
theorem heavy_degree_col (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α)
    (Y : Finset β) {θ : ℝ} (hθ : 0 ≤ θ) {a : ℕ} (ha : a ≤ X.card) (ha0 : 0 < a) :
    prob (X.powersetCard a)
        (fun U => ∃ i ∈ I, ∃ y ∈ heavyCol (J i) X Y θ,
          4*(((a:ℝ)/X.card) * (nbc (J i) y X).card) ≤ ((U ∩ nbc (J i) y X).card : ℝ)) ≤
      I.card * (Y.card * (exp 1/4)^(4*(((a:ℝ)/X.card) * θ))) := by
  have h := heavy_degree I (fun i => tr (J i)) Y X hθ ha ha0
  simp only [nbr_tr] at h
  exact h

/-- The two column events. -/
def ColBad (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α) (Y : Finset β)
    (θ u : ℝ) (a : ℕ) (q : Finset α × Finset β) : Prop :=
  (∃ i ∈ I, u ≤ ((q.2 ∩ heavyCol (J i) X Y θ).card : ℝ)) ∨
  (∃ i ∈ I, ∃ y ∈ heavyCol (J i) X Y θ,
    4*(((a:ℝ)/X.card) * (nbc (J i) y X).card) ≤ ((q.1 ∩ nbc (J i) y X).card : ℝ))

theorem col_bad_prob (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α) (Y : Finset β)
    {a n : ℕ} (ha : a ≤ X.card) (hn : n ≤ Y.card) (ha0 : 0 < a)
    {θ u ν : ℝ} (hθ : 0 ≤ θ)
    (hν : ∀ i ∈ I, ((n:ℝ)/Y.card) * (heavyCol (J i) X Y θ).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n) (ColBad I J X Y θ u a) ≤
      I.card * (exp 1*ν/u)^u +
      I.card * (Y.card * (exp 1/4)^(4*(((a:ℝ)/X.card) * θ))) := by
  have hY : (0:ℝ) < (Y.powersetCard n).card := pop_pos hn
  have hX : (0:ℝ) < (X.powersetCard a).card := pop_pos ha
  unfold ColBad
  refine (prob_or _ _ _).trans (add_le_add ?_ ?_)
  · rw [prob_flip]
    have := prob_const (Y.powersetCard n) (X.powersetCard a) hX
      (fun V => ∃ i ∈ I, u ≤ ((V ∩ heavyCol (J i) X Y θ).card : ℝ))
    rw [this]
    exact heavy_sampled_col I J X Y θ hn hν hp hu
  · have := prob_const (X.powersetCard a) (Y.powersetCard n) hY
      (fun U => ∃ i ∈ I, ∃ y ∈ heavyCol (J i) X Y θ,
        4*(((a:ℝ)/X.card) * (nbc (J i) y X).card) ≤ ((U ∩ nbc (J i) y X).card : ℝ))
    rw [this]
    exact heavy_degree_col I J X Y hθ ha ha0

/-- **Rows and columns together: a good sample exists** when the row bound `B` and the
column bound add up to less than one. -/
theorem sample_good_two (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {a n : ℕ}
    (ha : a ≤ X.card) (hn : n ≤ Y.card) (ha0 : 0 < a)
    {θ u u₃ θc uc νc B : ℝ} (hθc : 0 ≤ θc)
    (hrow : prob (X.powersetCard a ×ˢ Y.powersetCard n) (SampleBad I J L 𝒰 X Y θ u u₃ a n) ≤ B)
    (hν : ∀ i ∈ I, ((n:ℝ)/Y.card) * (heavyCol (J i) X Y θc).card ≤ νc) (hp : 0 < νc)
    (hu : νc ≤ uc)
    (hsmall : B + (I.card * (exp 1*νc/uc)^uc +
      I.card * (Y.card * (exp 1/4)^(4*(((a:ℝ)/X.card) * θc)))) < 1) :
    ∃ U V, U ⊆ X ∧ U.card = a ∧ V ⊆ Y ∧ V.card = n ∧
      ¬ SampleBad I J L 𝒰 X Y θ u u₃ a n (U, V) ∧ ¬ ColBad I J X Y θc uc a (U, V) := by
  have hne : (X.powersetCard a ×ˢ Y.powersetCard n).Nonempty := by
    rw [nonempty_product]
    exact ⟨powersetCard_nonempty.mpr ha, powersetCard_nonempty.mpr hn⟩
  have hb := (prob_or (X.powersetCard a ×ˢ Y.powersetCard n)
    (SampleBad I J L 𝒰 X Y θ u u₃ a n) (ColBad I J X Y θc uc a)).trans
    (add_le_add hrow (col_bad_prob I J X Y ha hn ha0 hθc hν hp hu))
  obtain ⟨q, hq, hgood⟩ := exists_good hne (lt_of_le_of_lt hb hsmall)
  rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
  exact ⟨q.1, q.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2, fun h => hgood (Or.inl h),
    fun h => hgood (Or.inr h)⟩

end TheoremP.Light.Classes
