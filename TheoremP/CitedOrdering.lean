module

public import TheoremP.Cited

@[expose] public section

/-!
# Izgarshev §4.4 (the triangular order), proved

`IzgarshevOrder` (`Cited.lean`) was a cited input of Theorem P: on the good standard pairs of
layer `j`, `Support k i` and `k ≠ i` give `key k < key i`.  This file proves it, for every
`B` (not only `B = p^a`), as `izgarshevOrder`.

Write `k = (A, C)`, `i = (A', C')`, `λ` and `λ'` for their shapes, and let `T` be the term of
`P_i` that `Support k i` provides.  Its edges are row-preserving for `i` and stay in one block of
`k`; they match the tail labels of `A'` with those of `C'`.  Three facts follow.

* **(a) counts**: for each column `c < λ₁`, the tail labels of `A'` (and, through `T`, those of
  `C'`) fill all but one cell of column `c` of `A` (of `C`).
* **(b) range**: the tail labels of `A'` and `C'` lie in the columns `< λ₁` of `A` and `C`.
* **(c) distinct columns**: two labels of one tail row of `A'` (of `C'`) lie in different
  columns of `A` (of `C`).

From (a)–(c), with only the lattice property of `A` and `C`:

* **Shapes (dominance).**  For every `R`, the labels in rows `1..R` of `C'` are at most as many
  as those in rows `1..R` of `C`: in column `c` of `C` they number at most `R` (by (c)) and at
  most the tail cells of the column (by (a)), and the column has at least that many cells in
  rows `1..R`.  So `λ' ⊴ λ`, hence `λ' ≤ λ` lexicographically (`shape_le`).
* **Words (first difference).**  At the first label `x` where the row words `w` (of `A` or
  `C`) and `w'` (of `A'` or `C'`) differ, `w x < w' x`.  If `w' x < w x`, take the label `z`
  in the cell of `w` at row `w' x` in the column of `x`; it comes before `x`, so `w' z = w z`.
  If `w' x ≥ 1` this puts `x, z` in one row of `w'` and one column of `w`, against (c); if
  `w' x = 0`, then `x` and `z` are two cells of that column outside the tail of `w'`, against
  (a) (`word_le`).

Hence `key k ≤ key i`, with equality only for `k = i` (`key_injective`).  This is the written
argument of paper Proposition 4.8 / Izgarshev §4.4, here checked by Lean.

Written by the Lean thread "Formalize Theorem P's cited inputs in Lean" (account 3),
21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.CitedOrdering
open Words

set_option linter.unusedSectionVars false

/-! ### Lists of the same length, compared lexicographically -/

lemma ofFn_lt_ofFn : ∀ {m : ℕ} {f g : Fin m → ℕ} (t : Fin m), (∀ s < t, f s = g s) →
    f t < g t → List.ofFn f < List.ofFn g
  | 0, _, _, t, _, _ => t.elim0
  | m + 1, f, g, t, hpre, ht => by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff]
    by_cases h0 : t = 0
    · subst h0; exact Or.inl ht
    · refine Or.inr ⟨hpre 0 (Fin.pos_iff_ne_zero.mpr h0), ?_⟩
      refine ofFn_lt_ofFn (t.pred h0) (fun s hs => hpre s.succ ?_) (by simpa using ht)
      rw [Fin.lt_pred_iff] at hs; exact hs

/-- If at the first index where `f` and `g` differ we never have `g < f`, then
`ofFn f ≤ ofFn g`. -/
lemma ofFn_le_ofFn {m : ℕ} {f g : Fin m → ℕ}
    (h : ∀ t : Fin m, (∀ s < t, f s = g s) → ¬ g t < f t) : List.ofFn f ≤ List.ofFn g := by
  by_cases hfg : f = g
  · subst hfg; exact le_rfl
  · have hex : (univ.filter fun t => f t ≠ g t).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
      exact hfg (funext fun t => by simpa using hne (mem_univ t))
    set t := (univ.filter fun t => f t ≠ g t).min' hex
    have ht : f t ≠ g t := (mem_filter.mp (min'_mem _ hex)).2
    have hpre : ∀ s < t, f s = g s := by
      intro s hs; by_contra hne
      exact absurd (min'_le _ s (by simp [hne])) (not_le.mpr hs)
    exact le_of_lt (ofFn_lt_ofFn t hpre
      (lt_of_le_of_ne (not_lt.mp (h t hpre)) ht))

/-! ### Lattice words: column strictness -/

variable {N : ℕ} {w w' : Fin N → ℕ}

lemma cnt_mono (w : Fin N → ℕ) (ρ : ℕ) {a b : ℕ} (h : a ≤ b) : cnt w ρ a ≤ cnt w ρ b := by
  unfold cnt
  exact card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨by omega, hx.2⟩

lemma cnt_anti (hw : Lattice w) (a : ℕ) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : cnt w ρ' a ≤ cnt w ρ a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (hw _ a).trans ih

lemma cnt_succ_of_ne (w : Fin N → ℕ) {ρ : ℕ} (x : Fin N) (h : w x ≠ ρ) :
    cnt w ρ (x.val + 1) = cnt w ρ x.val := by
  unfold cnt; congr 1; ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
    · exact h1
    · exact absurd (h2 ▸ congrArg w (Fin.ext h1)).symm h
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma cnt_succ_self (w : Fin N → ℕ) (x : Fin N) :
    cnt w (w x) (x.val + 1) = col w x + 1 := by
  unfold col cnt
  rw [← card_insert_of_notMem (s := univ.filter fun z : Fin N => z.val < x.val ∧ w z = w x)
    (a := x) (by simp)]
  congr 1; ext z
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Fin.ext h1)
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, h2⟩

/-- In a lattice word, every row `ρ` above the row of `x` has more than `col x` labels
before `x`. -/
lemma col_lt_cnt (hw : Lattice w) (x : Fin N) {ρ : ℕ} (hρ : ρ < w x) :
    col w x < cnt w ρ x.val := by
  have h1 := cnt_anti hw (x.val + 1) hρ.le
  rw [cnt_succ_self, cnt_succ_of_ne w x hρ.ne'] at h1
  omega

/-- **Column strictness**: the cell above `x` in its column holds an earlier label. -/
lemma lt_of_col_eq (hw : Lattice w) {x z : Fin N} (hz : w z < w x) (hc : col w z = col w x) :
    z < x := by
  by_contra hzx
  have h1 := col_lt_cnt hw x hz
  have h2 : cnt w (w z) x.val ≤ cnt w (w z) z.val := cnt_mono w _ (not_lt.mp hzx)
  have h3 : col w z = cnt w (w z) z.val := rfl
  omega

/-- Every cell of column `c` above a cell of that column is filled. -/
lemma exists_above (hw : Lattice w) (x : Fin N) {ρ : ℕ} (hρ : ρ ≤ w x) :
    ∃ z, w z = ρ ∧ col w z = col w x :=
  col_surj ((col_lt_content (w := w) x).trans_le (content_le_of_le hw hρ))

/-! ### The abstract comparison -/

/-- The hypotheses (a)–(c) of the module docstring, for a row word `w` (of `A` or `C`, the
pair `k`) and a row word `w'` (of `A'` or `C'`, the pair `i`), with `L = λ₁` of `k`. -/
structure Fits (w w' : Fin N → ℕ) (L : ℕ) : Prop where
  lat : Lattice w
  counts : ∀ c < L, (univ.filter fun x => w' x ≠ 0 ∧ col w x = c).card + 1 =
    (univ.filter fun x => col w x = c).card
  tailW : ∀ x, w x ≠ 0 → col w x < L
  tailW' : ∀ x, w' x ≠ 0 → col w x < L
  distinct : ∀ x x', w' x ≠ 0 → x ≠ x' → w' x = w' x' → col w x ≠ col w x'

namespace Fits
variable {L : ℕ} (hF : Fits w w' L)
include hF

/-- **First difference.** -/
lemma not_lt_at_first {x : Fin N} (hpre : ∀ z < x, w z = w' z) : ¬ w' x < w x := by
  intro hlt
  by_cases h0 : w' x = 0
  · -- `x` and the cell in row `0` of its column are both outside the tail of `w'`
    have hx0 : w x ≠ 0 := by omega
    have hcL := hF.tailW x hx0
    obtain ⟨z, hz, hzc⟩ := exists_above hF.lat x (Nat.zero_le (w x))
    have hzx : z < x := lt_of_col_eq hF.lat (by omega) hzc
    have hz' : w' z = 0 := (hpre z hzx).symm.trans hz
    have hcnt := hF.counts _ hcL
    have hsub : (univ.filter fun y => w' y ≠ 0 ∧ col w y = col w x) ⊆
        ((univ.filter fun y => col w y = col w x).erase x).erase z := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun h => hy.1 (h ▸ hz'), fun h => hy.1 (h ▸ h0), hy.2⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp [hzc, hzx.ne]), card_erase_of_mem (by simp)] at this
    have hpos : 2 ≤ (univ.filter fun y => col w y = col w x).card := by
      rw [← card_pair hzx.ne]
      exact card_le_card fun y hy => by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [hzc]
    omega
  · -- the cell of `w` at row `w' x`, column `col w x`, is an earlier label of the same row of `w'`
    obtain ⟨z, hz, hzc⟩ := exists_above hF.lat x hlt.le
    have hzx : z < x := lt_of_col_eq hF.lat (by omega) hzc
    have hz' : w' z = w' x := (hpre z hzx).symm.trans hz
    exact hF.distinct x z h0 hzx.ne' hz'.symm hzc.symm

/-- **Words**: `ofFn w ≤ ofFn w'`. -/
lemma word_le : List.ofFn w ≤ List.ofFn w' :=
  ofFn_le_ofFn fun _ hpre => hF.not_lt_at_first hpre

/-- Rows `1..R`: the labels `x` with `1 ≤ w x ≤ R`. -/
def band (w : Fin N → ℕ) (R : ℕ) : Finset (Fin N) :=
  univ.filter fun x => 1 ≤ w x ∧ w x ≤ R

omit hF in
lemma mem_band {w : Fin N → ℕ} {R : ℕ} {x : Fin N} : x ∈ band w R ↔ 1 ≤ w x ∧ w x ≤ R := by
  unfold band; simp

/-- Column by column: the labels of `band w' R` in column `c` of `w` are at most as many as
the cells of that column in rows `1..R`. -/
lemma col_band_le (R : ℕ) {c : ℕ} (hc : c < L) :
    ((band w' R).filter fun x => col w x = c).card ≤
      ((band w R).filter fun x => col w x = c).card := by
  set S := (band w' R).filter fun x => col w x = c
  set s := S.card
  have hmem : ∀ x ∈ S, (1 ≤ w' x ∧ w' x ≤ R) ∧ col w x = c := fun x hx => by
    have h1 := mem_filter.mp hx
    exact ⟨(mem_filter.mp h1.1).2, h1.2⟩
  -- `s ≤ R`: distinct rows of `w'`
  have hsR : s ≤ R := by
    have : s ≤ (Icc 1 R).card := card_le_card_of_injOn w' (fun x hx => by
        have := hmem x hx
        simpa using this.1)
      (fun x hx y hy hxy => by
        have hx := hmem x (mem_coe.mp hx)
        have hy := hmem y (mem_coe.mp hy)
        by_contra hne
        exact hF.distinct x y (by omega) hne hxy (hx.2.trans hy.2.symm))
    simpa using this
  -- `s + 1 ≤ #column c`
  have hsa : s + 1 ≤ (univ.filter fun x => col w x = c).card := by
    rw [← hF.counts c hc]
    refine Nat.add_le_add_right (card_le_card fun x hx => ?_) 1
    have hx := hmem x hx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by omega, hx.2⟩
  -- column `c` of `w` has its cells in rows `0, 1, ..., a_c − 1`
  have hrows : ∀ ρ, ρ ≤ s → c < content w ρ := by
    intro ρ hρ
    by_contra hle
    push Not at hle
    have : (univ.filter fun x => col w x = c).card ≤ (range ρ).card :=
      card_le_card_of_injOn w (fun x hx => by
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          have := (col_lt_content (w := w) x).trans_le (content_le_of_le hF.lat hge)
          omega)
        (fun x hx y hy hxy => by
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          exact col_inj hxy (hx.trans hy.symm))
    simp only [card_range] at this
    omega
  calc s = (Icc 1 s).card := by simp
    _ ≤ (((band w R).filter fun x => col w x = c).image w).card := by
        refine card_le_card fun ρ hρ => ?_
        simp only [mem_Icc] at hρ
        obtain ⟨x, hx, hxc⟩ := col_surj (hrows ρ hρ.2)
        exact mem_image.mpr ⟨x, by simp [band, hx, hxc]; omega, hx⟩
    _ ≤ _ := card_image_le

/-- **Dominance**: rows `1..R` of `w'` hold at most as many labels as rows `1..R` of `w`. -/
lemma band_le (R : ℕ) : (band w' R).card ≤ (band w R).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => col w x) (t := range L) (fun x hx => by
      have hx := mem_band.mp hx
      simpa using hF.tailW' x (by omega))]
  calc ∑ c ∈ range L, ((band w' R).filter fun x => col w x = c).card
      ≤ ∑ c ∈ range L, ((band w R).filter fun x => col w x = c).card :=
        sum_le_sum fun c hc => hF.col_band_le R (mem_range.mp hc)
    _ = ((band w R).filter fun x => col w x < L).card := by
        rw [card_eq_sum_card_fiberwise (f := fun x => col w x) (t := range L) (fun x hx => by
          simpa using (mem_filter.mp hx).2)]
        refine sum_congr rfl fun c hc => ?_
        congr 1; ext x; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ mem_range.mp hc⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    _ ≤ (band w R).card := card_filter_le _ _

end Fits

lemma band_card (w : Fin N → ℕ) (R : ℕ) :
    (Fits.band w R).card = ∑ ρ ∈ Icc 1 R, content w ρ := by
  rw [card_eq_sum_card_fiberwise (f := w) (t := Icc 1 R) (fun x hx => by
    have hx := Fits.mem_band.mp hx; simpa using hx)]
  refine sum_congr rfl fun ρ hρ => ?_
  unfold content; congr 1; ext x
  simp only [mem_filter, Fits.mem_band, mem_univ, true_and, mem_Icc] at hρ ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

/-- **Shapes**: `w'` has a lexicographically smaller (or equal) list of tail-row lengths. -/
lemma shape_le {L n : ℕ} (hF : Fits w w' L) :
    List.ofFn (fun ρ : Fin n => content w' (ρ + 1)) ≤
      List.ofFn (fun ρ : Fin n => content w (ρ + 1)) := by
  refine ofFn_le_ofFn fun t hpre hlt => ?_
  have h := hF.band_le (t.val + 1)
  rw [band_card, band_card, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)] at h
  have hsum : ∑ ρ ∈ Icc 1 t.val, content w' ρ = ∑ ρ ∈ Icc 1 t.val, content w ρ := by
    refine sum_congr rfl fun ρ hρ => ?_
    simp only [mem_Icc] at hρ
    have := hpre ⟨ρ - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
    simp only at this
    rwa [Nat.sub_add_cancel hρ.1] at this
  omega

end TheoremP.CitedOrdering

/-! ### The good pairs -/

namespace TheoremP.Tableau.GoodPair
open Words CitedOrdering

variable {n B j : ℕ}

/-- The data that `Support k i` provides, as the hypotheses of `Fits`, on the `A` side and on
the `C` side. -/
theorem fits_of_support {k i : GoodPair n B j} (h : Support k i) :
    Fits k.wA i.wA k.lam1 ∧ Fits k.wC i.wC k.lam1 := by
  obtain ⟨T, hT, hin, hcnt, hdist⟩ := h
  obtain ⟨hT1, hT2, hT3, hT4⟩ := (mem_filter.mp hT).2
  -- edges ↔ tail labels of `A'`, column by column
  have hA : ∀ c, (T.filter fun e => k.colA e.1 = c).card =
      (univ.filter fun x => i.wA x ≠ 0 ∧ k.colA x = c).card := by
    intro c
    refine card_nbij (fun e => e.1) (fun e he => ?_) (fun e he f hf hef => ?_) (fun x hx => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(hT1 e he.1).1, he.2⟩
    · simp only [coe_filter, Set.mem_ofPred_eq] at he hf
      exact Prod.ext hef ((hT2 e he.1 f hf.1).mp hef)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      obtain ⟨y, hy⟩ := hT3 x hx.1
      exact ⟨(x, y), by simp [hy, hx.2], rfl⟩
  -- edges ↔ tail labels of `C'`, column by column
  have hC : ∀ c, (T.filter fun e => k.colA e.1 = c).card =
      (univ.filter fun y => i.wC y ≠ 0 ∧ k.colC y = c).card := by
    intro c
    refine card_nbij (fun e => e.2) (fun e he => ?_) (fun e he f hf hef => ?_) (fun y hy => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(hT1 e he.1).2 ▸ (hT1 e he.1).1, (hin e he.1).2 ▸ he.2⟩
    · simp only [coe_filter, Set.mem_ofPred_eq] at he hf
      exact Prod.ext ((hT2 e he.1 f hf.1).mpr hef) hef
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      obtain ⟨x, hx⟩ := hT4 y hy.1
      exact ⟨(x, y), by simp [hx, (hin _ hx).2, hy.2], rfl⟩
  have hcolCA : ∀ c (hc : c < k.lam1), (univ.filter fun y => k.colC y = c).card =
      (univ.filter fun x => k.colA x = c).card := by
    intro c hc
    rw [← k.card_rows_block ⟨c, hc⟩, k.card_col ⟨c, hc⟩]
  refine ⟨⟨k.latA, fun c hc => ?_, fun x hx => k.colA_lt hx, fun x hx => ?_, hdist⟩,
    ⟨k.latC, fun c hc => ?_, fun y hy => k.colC_lt hy, fun y hy => ?_, ?_⟩⟩
  · rw [← hA, hcnt c hc]
  · obtain ⟨y, hy⟩ := hT3 x hx
    exact (hin _ hy).1
  · rw [← hC, hcnt c hc, hcolCA c hc]
  · obtain ⟨x, hx⟩ := hT4 y hy
    have h1 := (hin _ hx).1
    have h2 : k.colA x = col k.wC y := (hin _ hx).2
    rw [← h2]; exact h1
  · intro y y' hy hne hrow
    obtain ⟨x, hx⟩ := hT4 y hy
    obtain ⟨x', hx'⟩ := hT4 y' (hrow ▸ hy)
    have hxx : x ≠ x' := fun h => hne ((hT2 _ hx _ hx').mp h)
    have hrowA : i.wA x = i.wA x' := by
      rw [(hT1 _ hx).2, (hT1 _ hx').2]; exact hrow
    have := hdist x x' (hT1 _ hx).1 hxx hrowA
    rw [(hin _ hx).2, (hin _ hx').2] at this
    exact this

/-- **Izgarshev §4.4**, for every `B`: `Support k i` with `k ≠ i` gives `key k < key i`. -/
theorem key_lt_of_support {k i : GoodPair n B j} (hne : k ≠ i) (h : Support k i) :
    k.key < i.key := by
  obtain ⟨hFA, hFC⟩ := fits_of_support h
  have hshape : i.shape ≤ k.shape := shape_le hFC
  have hA : List.ofFn k.wA ≤ List.ofFn i.wA := hFA.word_le
  have hC : List.ofFn k.wC ≤ List.ofFn i.wC := hFC.word_le
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  rcases le_iff_lt_or_eq.mp hshape with hs | hs
  · exact Or.inl (OrderDual.toDual_lt_toDual.mpr hs)
  · refine Or.inr ⟨by rw [hs], ?_⟩
    show toLex (List.ofFn k.wA, List.ofFn k.wC) < toLex (List.ofFn i.wA, List.ofFn i.wC)
    rw [Prod.Lex.toLex_lt_toLex]
    rcases le_iff_lt_or_eq.mp hA with ha | ha
    · exact Or.inl ha
    · refine Or.inr ⟨ha, ?_⟩
      rcases le_iff_lt_or_eq.mp hC with hc | hc
      · exact hc
      · exact absurd (key_injective (by unfold key; rw [hs, ha, hc])) hne

end TheoremP.Tableau.GoodPair

namespace TheoremP

/-- **The cited input `ordering` (Izgarshev §4.4), proved.**  Exactly the statement of the
field `CitedInputs.ordering`. -/
theorem izgarshevOrder : IzgarshevOrder :=
  fun _ _ _ _ _ _ _ _ hne h => Tableau.GoodPair.key_lt_of_support hne h

end TheoremP
