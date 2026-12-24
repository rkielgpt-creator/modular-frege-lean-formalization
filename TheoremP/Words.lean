module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Standard tableaux as lattice words

A standard Young tableau with `N` cells is encoded by its row word `w : Fin N → ℕ`: label `x`
sits in row `w x`, in column `col w x` = the number of earlier labels in the same row.  The
word is a *lattice* (Yamanouchi) word when every prefix has at least as many `ρ`s as
`(ρ+1)`s; these are exactly the row words of standard tableaux, and the row lengths are the
`content`.  This file has the facts about columns and cells that the block decompositions of
paper §4.2 use; nothing here depends on the lattice condition except `content_anti`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.Words

variable {N : ℕ}

/-- The number of `ρ`s among the first `a` letters. -/
def cnt (w : Fin N → ℕ) (ρ a : ℕ) : ℕ := (univ.filter fun x : Fin N => x.val < a ∧ w x = ρ).card

/-- The length of row `ρ`. -/
def content (w : Fin N → ℕ) (ρ : ℕ) : ℕ := (univ.filter fun x : Fin N => w x = ρ).card

/-- The column of label `x`: the number of earlier labels in its row. -/
def col (w : Fin N → ℕ) (x : Fin N) : ℕ := cnt w (w x) x.val

/-- The lattice (Yamanouchi) condition. -/
def Lattice (w : Fin N → ℕ) : Prop := ∀ ρ a, cnt w (ρ + 1) a ≤ cnt w ρ a

variable {w : Fin N → ℕ}

lemma cnt_N (w : Fin N → ℕ) (ρ : ℕ) : cnt w ρ N = content w ρ := by
  unfold cnt content; congr 1; ext x; simp

lemma col_lt_content (x : Fin N) : col w x < content w (w x) := by
  unfold col cnt content
  refine Finset.card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2
  · have := h (by simp : x ∈ univ.filter fun y : Fin N => w y = w x)
    simp at this

lemma col_lt_col {x y : Fin N} (h : w x = w y) (hxy : x < y) : col w x < col w y := by
  unfold col cnt
  rw [h]
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨lt_trans hz.1 hxy, hz.2⟩
  · have := hs (by simp [hxy, h] : x ∈ univ.filter fun z : Fin N => z.val < y.val ∧ w z = w y)
    simp at this

lemma col_inj {x y : Fin N} (h : w x = w y) (hc : col w x = col w y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd hc (col_lt_col h hxy).ne
  · exact hxy
  · exact absurd hc (col_lt_col h.symm hxy).ne'

lemma card_row (w : Fin N → ℕ) (ρ : ℕ) : Fintype.card {x // w x = ρ} = content w ρ := by
  rw [Fintype.card_subtype]; rfl

/-- Row `ρ`, labelled by columns. -/
def colEquiv (w : Fin N → ℕ) (ρ : ℕ) : {x // w x = ρ} ≃ Fin (content w ρ) :=
  Equiv.ofBijective (fun x => ⟨col w x, by have := col_lt_content (w := w) x.1; rwa [x.2] at this⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card, card_row, Fintype.card_fin]
    refine ⟨fun x y hxy => Subtype.ext (col_inj (x.2.trans y.2.symm) ?_), rfl⟩
    simpa using congrArg Fin.val hxy

@[simp] lemma colEquiv_val (ρ : ℕ) (x : {x // w x = ρ}) : (colEquiv w ρ x : ℕ) = col w x := rfl

lemma col_surj {ρ c : ℕ} (hc : c < content w ρ) : ∃ x, w x = ρ ∧ col w x = c :=
  ⟨((colEquiv w ρ).symm ⟨c, hc⟩).1, ((colEquiv w ρ).symm ⟨c, hc⟩).2, by
    exact congrArg Fin.val ((colEquiv w ρ).apply_symm_apply ⟨c, hc⟩)⟩

/-- Column `c`, labelled by rows. -/
def rowEquiv (w : Fin N → ℕ) (c : ℕ) : {x // col w x = c} ≃ {ρ : ℕ // c < content w ρ} :=
  Equiv.ofBijective (fun x => ⟨w x, by have := col_lt_content (w := w) x.1; rwa [x.2] at this⟩) <| by
    refine ⟨fun x y hxy => Subtype.ext (col_inj (by simpa using hxy) (x.2.trans y.2.symm)),
      fun ρ => ?_⟩
    obtain ⟨x, hx, hc⟩ := col_surj ρ.2
    exact ⟨⟨x, hc⟩, Subtype.ext hx⟩

@[simp] lemma rowEquiv_val (c : ℕ) (x : {x // col w x = c}) : (rowEquiv w c x : ℕ) = w x := rfl

/-- The number of labels of row `ρ` in the columns `< L`. -/
lemma card_row_col_lt (w : Fin N → ℕ) (ρ L : ℕ) :
    (univ.filter fun x => w x = ρ ∧ col w x < L).card = min (content w ρ) L := by
  rw [← Fin.card_filter_val_lt (n := content w ρ) (m := L)]
  have h1 : (univ.filter fun x => w x = ρ ∧ col w x < L).card =
      Fintype.card {x : {x // w x = ρ} // col w x < L} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, ← Fintype.card_subtype]
  exact Fintype.card_congr ((colEquiv w ρ).subtypeEquiv fun x => by simp)

/-! ### The lattice condition -/

lemma content_anti (hw : Lattice w) (ρ : ℕ) : content w (ρ + 1) ≤ content w ρ := by
  rw [← cnt_N, ← cnt_N]; exact hw ρ N

lemma content_le_of_le (hw : Lattice w) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : content w ρ' ≤ content w ρ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (content_anti hw _).trans ih

end TheoremP.Words
