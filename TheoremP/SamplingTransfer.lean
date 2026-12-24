module

public import TheoremP.LightProb

@[expose] public section

/-!
# From a uniform restriction to a uniform pair of free subsets (referee's line B2)

`audits/base-ratio-read.md` §4, B2: the sampling statements are about a uniform pair of
subsets, while the count averages over uniform restrictions.  The passage is the general
fact below: a map all of whose fibres have the same size preserves probabilities.

* `prob_of_fibers`: if `f` maps `s` into `T` and every fibre over `T` has `c > 0` elements,
  then `prob s (B ∘ f) = prob T B`.
* `prob_or_fibers`, `exists_good_fibers`: an event `A` on restrictions (the count) and an
  event `B` on pairs (the sampling): if their failure probabilities add up to less than one,
  some restriction is good for both.

* `Rest`, `rests`, `rests_fiber`, `prob_rests`, `exists_good_rest`: the instance.  A
  restriction with free sets `(U, V)` is a bijection between the deleted rows and the
  deleted columns; each pair has `m!` of them.

Not here: the identification of `Rest` with the restriction type used by the trees and the
count (`Rest` is this file's own model of a matching of the deleted labels).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical

variable {γ δ : Type}

lemma card_of_fibers (s : Finset γ) (T : Finset δ) (f : γ → δ) (hf : ∀ x ∈ s, f x ∈ T)
    {c : ℕ} (hfib : ∀ y ∈ T, (s.filter fun x => f x = y).card = c) (B : δ → Prop) :
    (s.filter fun x => B (f x)).card = c * (T.filter B).card := by
  have hmap : ∀ x ∈ s.filter (fun x => B (f x)), f x ∈ T.filter B := fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hf x hx.1, hx.2⟩
  rw [card_eq_sum_card_fiberwise hmap, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← hfib y (mem_filter.mp hy).1]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, (mem_filter.mp hy).2⟩, rfl⟩

/-- **Equal fibres preserve probabilities.** -/
theorem prob_of_fibers (s : Finset γ) (T : Finset δ) (f : γ → δ) (hf : ∀ x ∈ s, f x ∈ T)
    {c : ℕ} (hc : 0 < c) (hfib : ∀ y ∈ T, (s.filter fun x => f x = y).card = c)
    (B : δ → Prop) : prob s (fun x => B (f x)) = prob T B := by
  unfold prob
  have h1 := card_of_fibers s T f hf hfib B
  have h2 := card_of_fibers s T f hf hfib (fun _ => True)
  simp only [filter_true] at h2
  rw [h1, h2]
  push_cast
  have : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [mul_div_mul_left _ _ this]

/-- The union-bound form: an event `A` on `s` and an event `B` on `T`; the probability on `s`
that `A` holds or the image is `B`-bad is at most `prob s A + prob T B`. -/
theorem prob_or_fibers (s : Finset γ) (T : Finset δ) (f : γ → δ) (hf : ∀ x ∈ s, f x ∈ T)
    {c : ℕ} (hc : 0 < c) (hfib : ∀ y ∈ T, (s.filter fun x => f x = y).card = c)
    (A : γ → Prop) (B : δ → Prop) :
    prob s (fun x => A x ∨ B (f x)) ≤ prob s A + prob T B := by
  rw [← prob_of_fibers s T f hf hc hfib B]
  exact prob_or s A _

/-- **A restriction good for both exists** when the two failure probabilities add up to
less than one. -/
theorem exists_good_fibers (s : Finset γ) (T : Finset δ) (f : γ → δ) (hf : ∀ x ∈ s, f x ∈ T)
    {c : ℕ} (hc : 0 < c) (hfib : ∀ y ∈ T, (s.filter fun x => f x = y).card = c)
    (hT : T.Nonempty) (A : γ → Prop) (B : δ → Prop) (h : prob s A + prob T B < 1) :
    ∃ x ∈ s, ¬ A x ∧ ¬ B (f x) := by
  by_contra hno
  push Not at hno
  have hs : s.Nonempty := by
    obtain ⟨y, hy⟩ := hT
    have : 0 < (s.filter fun x => f x = y).card := by rw [hfib y hy]; exact hc
    obtain ⟨x, hx⟩ := card_pos.mp this
    exact ⟨x, (mem_filter.mp hx).1⟩
  have h1 : prob s (fun x => A x ∨ B (f x)) = 1 := by
    unfold prob
    rw [div_eq_one_iff_eq (by exact_mod_cast hs.card_pos.ne')]
    norm_cast
    apply congrArg card
    ext x
    simp only [mem_filter]
    refine ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
    by_cases ha : A x
    · exact Or.inl ha
    · exact Or.inr (hno x hx ha)
  have := prob_or_fibers s T f hf hc hfib A B
  linarith

/-! ## The matching instance -/

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- A restriction with free sets `q = (U, V)`: a bijection between the deleted rows and the
deleted columns. -/
abbrev Rest (X : Finset α) (Y : Finset β) (q : Finset α × Finset β) : Type :=
  ↥(X \ q.1) ≃ ↥(Y \ q.2)

/-- All restrictions leaving `a` rows and `n` columns free. -/
def rests (X : Finset α) (Y : Finset β) (a n : ℕ) :
    Finset (Σ q : Finset α × Finset β, Rest X Y q) :=
  (X.powersetCard a ×ˢ Y.powersetCard n).sigma fun _ => univ

/-- Each pair of free sets has exactly `m!` restrictions, `m` the number of deleted rows. -/
lemma rests_fiber (X : Finset α) (Y : Finset β) {a n m : ℕ} (hX : X.card = a + m)
    (hY : Y.card = n + m) (q : Finset α × Finset β)
    (hq : q ∈ X.powersetCard a ×ˢ Y.powersetCard n) :
    ((rests X Y a n).filter fun x => x.1 = q).card = m.factorial := by
  rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
  have h1 : Fintype.card ↥(X \ q.1) = m := by
    rw [Fintype.card_coe, card_sdiff_of_subset hq.1.1, hX, hq.1.2]; omega
  have h2 : Fintype.card ↥(Y \ q.2) = m := by
    rw [Fintype.card_coe, card_sdiff_of_subset hq.2.1, hY, hq.2.2]; omega
  have hcard : Fintype.card (Rest X Y q) = m.factorial := by
    have e : ↥(X \ q.1) ≃ ↥(Y \ q.2) := Fintype.equivOfCardEq (h1.trans h2.symm)
    rw [Fintype.card_equiv e, h1]
  rw [← hcard, ← card_univ]
  symm
  refine card_bij (fun g _ => ⟨q, g⟩) (fun g _ => ?_) (fun g _ g' _ h => ?_) (fun x hx => ?_)
  · rw [mem_filter]
    refine ⟨?_, rfl⟩
    unfold rests
    rw [mem_sigma]
    exact ⟨by rw [mem_product, mem_powersetCard, mem_powersetCard]; exact hq, mem_univ _⟩
  · exact eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨q', g⟩ := x
    obtain rfl : q' = q := (mem_filter.mp hx).2
    exact ⟨g, mem_univ _, rfl⟩

/-- **From a uniform restriction to a uniform pair of free subsets.**  An event that
depends only on the free sets has the same probability in both models. -/
theorem prob_rests (X : Finset α) (Y : Finset β) {a n m : ℕ} (hX : X.card = a + m)
    (hY : Y.card = n + m) (B : Finset α × Finset β → Prop) :
    prob (rests X Y a n) (fun x => B x.1) = prob (X.powersetCard a ×ˢ Y.powersetCard n) B :=
  prob_of_fibers (rests X Y a n) (X.powersetCard a ×ˢ Y.powersetCard n) Sigma.fst
    (fun x hx => by unfold rests at hx; exact (mem_sigma.mp hx).1) (Nat.factorial_pos m)
    (fun q hq => by convert rests_fiber X Y hX hY q hq) B

/-- **A restriction good for the count and for the sampling exists.** -/
theorem exists_good_rest (X : Finset α) (Y : Finset β) {a n m : ℕ} (hX : X.card = a + m)
    (hY : Y.card = n + m) (A : (Σ q : Finset α × Finset β, Rest X Y q) → Prop)
    (B : Finset α × Finset β → Prop)
    (h : prob (rests X Y a n) A + prob (X.powersetCard a ×ˢ Y.powersetCard n) B < 1) :
    ∃ x ∈ rests X Y a n, ¬ A x ∧ ¬ B x.1 := by
  refine exists_good_fibers (rests X Y a n) (X.powersetCard a ×ˢ Y.powersetCard n) Sigma.fst
    (fun x hx => by unfold rests at hx; exact (mem_sigma.mp hx).1)
    (Nat.factorial_pos m) (fun q hq => by convert rests_fiber X Y hX hY q hq) ?_ A B h
  rw [nonempty_product]
  exact ⟨powersetCard_nonempty.mpr (by omega), powersetCard_nonempty.mpr (by omega)⟩

end TheoremP.Light
