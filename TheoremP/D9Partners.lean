module

public import TheoremP.Matching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Item 2 of the 6d−9 port, sub-lemma D5: partners and residual lists (set level)

Sub-lemma D5 of the constant seat's list in `D9Decoder.lean` (MixedSwitching §Decoder,
"Record each actual partner … among ≤ 2n originally ρ′-free labels" and "For residual
present or Q edges, use the free neighbors of this stage's C …").  Stated for matchings as
sets, in the style of D1, D3, D4 there; the tree has to supply the hypotheses.

* `free_union`, `free_mono`: freeness in a union and in a subset.
* `partner_free`: an endpoint `w` of an actual edge `e ∈ T` is free in
  `ρ′ = ρ ∪ Com ∪ Fic` when `ρ ∪ T` is a matching, the commitments are other edges of `T`,
  and no fictitious edge meets `w`.
* `free_card_le`: the `ρ′`-free vertices are among the `ρ`-free ones, so there are at most as
  many labels (the `≤ 2n` of the note once `ρ` leaves `n + b` rows and `n` columns free).
* `residual_mem`: an edge of the stage's `C` that is still to be inserted lies in the list of
  edges of `C` with both endpoints free in the augmented matching `A`, when `A` together with
  the remaining insertions is a matching.
* `residual_card_le`: that list is contained in the free part of `C`, so it has at most as
  many elements as any bound on that part (the `≤ cn` of class selection).

* `partner_choices`: at least `n/3` fictitious partners (§Supports and weighted encoding).

Not here: that the tree's commitments, fictitious edges and remaining insertions satisfy
these hypotheses; exceptional queries (item 6 of the audit).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching

variable {a c : ℕ}

lemma free_union {X Y : Finset (E a c)} {w : Vtx a c} :
    Free (X ∪ Y) w ↔ Free X w ∧ Free Y w := by
  unfold Free
  constructor
  · exact fun h => ⟨fun e he => h e (mem_union_left _ he), fun e he => h e (mem_union_right _ he)⟩
  · rintro ⟨h1, h2⟩ e he
    rcases mem_union.mp he with he | he
    · exact h1 e he
    · exact h2 e he

lemma free_mono {X Y : Finset (E a c)} (h : X ⊆ Y) {w : Vtx a c} (hf : Free Y w) : Free X w :=
  fun e he => hf e (h he)

/-- In a matching, the only edge at an endpoint of `e` is `e`. -/
lemma at_unique {M : Finset (E a c)} (hM : IsMatching M) {e f : E a c} (he : e ∈ M)
    (hf : f ∈ M) {w : Vtx a c} (hwe : At w e) (hwf : At w f) : f = e := by
  cases w with
  | inl v =>
    have h1 : f.1 = e.1 := by rw [show f.1 = v from hwf, show e.1 = v from hwe]
    exact Prod.ext h1 ((hM f hf e he).mp h1)
  | inr v =>
    have h2 : f.2 = e.2 := by rw [show f.2 = v from hwf, show e.2 = v from hwe]
    exact Prod.ext ((hM f hf e he).mpr h2) h2

/-- **D5, partners.**  An endpoint of an actual edge is free in `ρ′`. -/
theorem partner_free {ρ T Com Fic : Finset (E a c)} (hM : IsMatching (ρ ∪ T))
    (hdisj : Disjoint ρ T) (hCom : Com ⊆ T) {e : E a c} (he : e ∈ T) (heC : e ∉ Com)
    {w : Vtx a c} (hw : At w e) (hFic : Free Fic w) : Free (ρ ∪ Com ∪ Fic) w := by
  rw [free_union, free_union]
  refine ⟨⟨fun f hf hwf => ?_, fun f hf hwf => ?_⟩, hFic⟩
  · have := at_unique hM (mem_union_right _ he) (mem_union_left _ hf) hw hwf
    exact (disjoint_left.mp hdisj) hf (this ▸ he)
  · have := at_unique hM (mem_union_right _ he) (mem_union_right _ (hCom hf)) hw hwf
    exact heC (this ▸ hf)

/-- **D5, the label count.**  The `ρ′`-free vertices in a set `W` are `ρ`-free. -/
theorem free_card_le {ρ ρ' : Finset (E a c)} (h : ρ ⊆ ρ') (W : Finset (Vtx a c)) :
    (W.filter fun w => Free ρ' w).card ≤ (W.filter fun w => Free ρ w).card :=
  card_le_card fun w hw => by
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, free_mono h hw.2⟩

/-- The list of the stage: edges of `C` with both endpoints free in `A`. -/
def freeList (C A : Finset (E a c)) : Finset (E a c) :=
  C.filter fun e => Free A (.inl e.1) ∧ Free A (.inr e.2)

/-- **D5, residual edges.**  Every edge of `C` still to be inserted is in the list. -/
theorem residual_mem {C A R : Finset (E a c)} (hM : IsMatching (A ∪ R)) (hdisj : Disjoint A R)
    {e : E a c} (heC : e ∈ C) (heR : e ∈ R) : e ∈ freeList C A := by
  unfold freeList
  rw [mem_filter]
  refine ⟨heC, fun f hf hwf => ?_, fun f hf hwf => ?_⟩
  · have := at_unique hM (mem_union_right _ heR) (mem_union_left _ hf)
      (w := .inl e.1) rfl hwf
    exact (disjoint_left.mp hdisj) hf (this ▸ heR)
  · have := at_unique hM (mem_union_right _ heR) (mem_union_left _ hf)
      (w := .inr e.2) rfl hwf
    exact (disjoint_left.mp hdisj) hf (this ▸ heR)

/-- **D5, the list is short** when the free part of `C` is: enlarging the matching only
shrinks the list. -/
theorem residual_card_le {C A A' : Finset (E a c)} (h : A ⊆ A') :
    (freeList C A').card ≤ (freeList C A).card :=
  card_le_card fun e he => by
    unfold freeList at he ⊢
    rw [mem_filter] at he ⊢
    exact ⟨he.1, free_mono h he.2.1, free_mono h he.2.2⟩

/-- **At least `n/3` fictitious partners.**  Among at least `n` free labels `Fr`, excluding
the neighbours in the prior union (`D₁`, fewer than `n/4` free ones by saturation), those in
the current `C` (`D₂`, fewer than `n/4`) and at most `n/6` further labels `D₃` (endpoints of
`T`, `E` and earlier fictitious partners) leaves at least `n/3`. -/
theorem partner_choices {β : Type} [DecidableEq β] (Fr D₁ D₂ D₃ : Finset β) {n : ℝ}
    (hFr : n ≤ (Fr.card : ℝ)) (h1 : ((Fr ∩ D₁).card : ℝ) < n/4)
    (h2 : ((Fr ∩ D₂).card : ℝ) < n/4) (h3 : (D₃.card : ℝ) ≤ n/6) :
    n/3 ≤ ((Fr \ (D₁ ∪ D₂ ∪ D₃)).card : ℝ) := by
  have hsub : Fr ⊆ (Fr \ (D₁ ∪ D₂ ∪ D₃)) ∪ ((Fr ∩ D₁) ∪ (Fr ∩ D₂) ∪ D₃) := by
    intro y hy
    by_cases h : y ∈ D₁ ∪ D₂ ∪ D₃
    · refine mem_union_right _ ?_
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hy, h⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hy, h⟩))
      · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
  have hc : Fr.card ≤ (Fr \ (D₁ ∪ D₂ ∪ D₃)).card + ((Fr ∩ D₁).card + (Fr ∩ D₂).card + D₃.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hcR : (Fr.card : ℝ) ≤ ((Fr \ (D₁ ∪ D₂ ∪ D₃)).card : ℝ) +
      (((Fr ∩ D₁).card : ℝ) + (Fr ∩ D₂).card + D₃.card) := by exact_mod_cast hc
  linarith

end TheoremP.Mobius.Deferred
