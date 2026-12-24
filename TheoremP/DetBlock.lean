module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Determinant square blocks (Lemma Δ; paper Lemma 4.3)

A square block has its row labels and column labels both identified with a finite type `α`
(of size `a = Fintype.card α`) through a reference bijection; the identity is the reference.
A set of edges `M : Finset (α × α)` is extended by a perfect matching
`P : Equiv.Perm α` when `P i = c` for every edge `(i, c) ∈ M`.
The block value is the signed count of perfect extensions,
`g M = ∑_{P ⊇ M} sign P`.

The three facts used in the paper:
* (a) `extension_row`, `extension_col`: `g M = ∑_c g (insert (v, c) M)` at any row `v`
  free in `M`, and the analogue at a free column.
* (b) `vanish`: `g M = 0` when two columns are free in `M`; hence when `|M| + 2 ≤ a`
  for a partial matching (`vanish_of_card`).
* (c) `unit`: `g M = 1 ∨ g M = -1` for a partial matching with `a - 1 ≤ |M|`.

These hold over `ℤ`, hence over every commutative ring by casting.  Izgarshev's
permanent blocks satisfy (b) only in characteristic 2.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

namespace TheoremP.DetBlock

open Finset Equiv

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `P` extends the edge set `M`. -/
def Extends (M : Finset (α × α)) (P : Perm α) : Prop :=
  ∀ e ∈ M, P e.1 = e.2

instance (M : Finset (α × α)) (P : Perm α) : Decidable (Extends M P) := by
  unfold Extends; infer_instance

/-- The determinant block value: the signed number of perfect extensions. -/
def g (M : Finset (α × α)) : ℤ :=
  ∑ P ∈ univ.filter (Extends M), (Perm.sign P : ℤ)

/-- A partial matching: two edges share a row iff they share a column. -/
def IsMatching (M : Finset (α × α)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ↔ e.2 = f.2)

/-- Rows and columns used by `M`. -/
def rows (M : Finset (α × α)) : Finset α := M.image Prod.fst
def cols (M : Finset (α × α)) : Finset α := M.image Prod.snd

lemma extends_insert {M : Finset (α × α)} {P : Perm α} {e : α × α} :
    Extends (insert e M) P ↔ P e.1 = e.2 ∧ Extends M P := by
  simp [Extends]

/-- Lemma Δ(a), rows: the extension identity at a row (no freeness needed). -/
theorem extension_row (M : Finset (α × α)) (v : α) :
    g M = ∑ c, g (insert (v, c) M) := by
  unfold g
  rw [← Finset.sum_fiberwise (s := univ.filter (Extends M)) (g := fun P => P v)]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext P
  simp [extends_insert, and_comm]

/-- Lemma Δ(a), columns: the extension identity at a column. -/
theorem extension_col (M : Finset (α × α)) (c : α) :
    g M = ∑ v, g (insert (v, c) M) := by
  unfold g
  rw [← Finset.sum_fiberwise (s := univ.filter (Extends M)) (g := fun P => P.symm c)]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext P
  simp only [mem_filter, mem_univ, true_and, extends_insert]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨by simp, h⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨h₂, by rw [← h₁]; simp⟩

/-- Lemma Δ(b): two free columns force the block value to vanish. -/
theorem vanish (M : Finset (α × α)) {c c' : α} (hne : c ≠ c')
    (hc : c ∉ cols M) (hc' : c' ∉ cols M) : g M = 0 := by
  unfold g
  refine Finset.sum_involution (fun P _ => Equiv.swap c c' * P) ?_ ?_ ?_ ?_
  · intro P _
    rw [Perm.sign_mul, Perm.sign_swap hne]; push_cast; ring
  · intro P _ _ h
    apply hne
    have := congrArg (fun Q : Perm α => Q (P⁻¹ c)) h
    simp [Perm.mul_apply] at this
    exact this.symm
  · intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP ⊢
    intro e he
    have hPe := hP e he
    have h1 : e.2 ≠ c := fun h => hc (by rw [cols, mem_image]; exact ⟨e, he, h⟩)
    have h2 : e.2 ≠ c' := fun h => hc' (by rw [cols, mem_image]; exact ⟨e, he, h⟩)
    simp [Perm.mul_apply, hPe, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro P _
    simp [← mul_assoc]

lemma card_cols_le (M : Finset (α × α)) : (cols M).card ≤ M.card :=
  Finset.card_image_le

/-- Lemma Δ(b), counting form: `g M = 0` when `|M| + 2 ≤ a`. -/
theorem vanish_of_card (M : Finset (α × α)) (h : M.card + 2 ≤ Fintype.card α) : g M = 0 := by
  have hcard : (cols M).card + 2 ≤ (univ : Finset α).card := by
    simp only [card_univ]; have := card_cols_le M; omega
  have hlt : 1 < ((univ : Finset α) \ cols M).card := by
    rw [card_sdiff_of_subset (subset_univ _)]; omega
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp hlt
  simp only [mem_sdiff, mem_univ, true_and] at hc hc'
  exact vanish M hne hc hc'

/-- Two perfect matchings that extend a partial matching with `a - 1` edges agree. -/
lemma unique_ext {M : Finset (α × α)} (hM : Fintype.card α ≤ M.card + 1)
    {P Q : Perm α} (hP : Extends M P) (hQ : Extends M Q) (hm : IsMatching M) :
    P = Q := by
  -- the rows of `M` are `M.card` distinct rows
  have hinj : Set.InjOn Prod.fst (M : Set (α × α)) := by
    intro e he f hf h
    exact Prod.ext h ((hm e he f hf).mp h)
  have hrows : (rows M).card = M.card := Finset.card_image_of_injOn hinj
  refine Equiv.ext fun i => ?_
  by_cases hi : i ∈ rows M
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    rw [hP e he, hQ e he]
  · -- `i` is the only free row; `P i` and `Q i` are both the only free column
    have hfree : ∀ j, j ≠ i → j ∈ rows M := by
      intro j hji
      by_contra hj
      have : rows M ⊆ univ \ {i, j} := by
        intro x hx; simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
        rintro (rfl | rfl) <;> contradiction
      have h2 : 2 ≤ Fintype.card α := by
        have := Finset.card_le_univ ({i, j} : Finset α)
        rwa [card_pair (Ne.symm hji)] at this
      have := card_le_card this
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_pair (Ne.symm hji)] at this
      omega
    by_contra hne
    -- some row j ≠ i has P j = Q i
    obtain ⟨j, hj⟩ : ∃ j, P j = Q i := ⟨P.symm (Q i), by simp⟩
    have hji : j ≠ i := by rintro rfl; exact hne (by simpa using hj)
    obtain ⟨e, he, rfl⟩ := mem_image.mp (hfree j hji)
    rw [hP e he, ← hQ e he] at hj
    exact hji (Q.injective hj)

/-- A partial matching extends to a perfect matching of the square block. -/
lemma exists_ext {M : Finset (α × α)} (hm : IsMatching M) :
    ∃ P : Perm α, Extends M P := by
  classical
  -- the partial bijection rows M → cols M
  have hinj : Set.InjOn Prod.fst (M : Set (α × α)) := by
    intro e he f hf h; exact Prod.ext h ((hm e he f hf).mp h)
  let e1 : {e // e ∈ M} → {i // i ∈ rows M} := fun e => ⟨e.1.1, mem_image_of_mem _ e.2⟩
  let e2 : {e // e ∈ M} → {c // c ∈ cols M} := fun e => ⟨e.1.2, mem_image_of_mem _ e.2⟩
  have b1 : Function.Bijective e1 := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), fun i => ?_⟩
    obtain ⟨e, he, hi⟩ := mem_image.mp i.2
    exact ⟨⟨e, he⟩, Subtype.ext hi⟩
  have b2 : Function.Bijective e2 := by
    refine ⟨fun x y h => Subtype.ext (Prod.ext ((hm x.1 x.2 y.1 y.2).mpr
      (congrArg Subtype.val h)) (congrArg Subtype.val h)), fun c => ?_⟩
    obtain ⟨e, he, hc⟩ := mem_image.mp c.2
    exact ⟨⟨e, he⟩, Subtype.ext hc⟩
  let e₀ : {i // i ∈ rows M} ≃ {c // c ∈ cols M} :=
    (Equiv.ofBijective e1 b1).symm.trans (Equiv.ofBijective e2 b2)
  refine ⟨Equiv.extendSubtype e₀, fun e he => ?_⟩
  have hrow : e.1 ∈ rows M := mem_image_of_mem _ he
  rw [Equiv.extendSubtype_apply_of_mem e₀ _ hrow]
  have : (Equiv.ofBijective e1 b1).symm ⟨e.1, hrow⟩ = ⟨e, he⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [e₀, Equiv.trans_apply, this]
  rfl

/-- Lemma Δ(c): a partial matching with at most one free row has value `±1`. -/
theorem unit {M : Finset (α × α)} (hm : IsMatching M) (hM : Fintype.card α ≤ M.card + 1) :
    g M = 1 ∨ g M = -1 := by
  obtain ⟨P, hP⟩ := exists_ext hm
  have : univ.filter (Extends M) = {P} := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hQ => (unique_ext hM hP hQ hm).symm, fun h => h ▸ hP⟩
  rw [g, this, sum_singleton]
  rcases Int.units_eq_one_or (Perm.sign P) with h | h <;> simp [h]

/-- Two edges of `M` into one column from different rows: no perfect extension. -/
theorem g_eq_zero_of_col_clash {M : Finset (α × α)} {x x' y : α} (hx : (x, y) ∈ M)
    (hx' : (x', y) ∈ M) (hne : x ≠ x') : g M = 0 := by
  unfold g
  rw [Finset.sum_eq_zero]
  intro P hP
  simp only [mem_filter, mem_univ, true_and, Extends] at hP
  exact absurd (P.injective ((hP _ hx).trans (hP _ hx').symm)) hne

/-- Two edges of `M` out of one row into different columns: no perfect extension. -/
theorem g_eq_zero_of_row_clash {M : Finset (α × α)} {x y y' : α} (hy : (x, y) ∈ M)
    (hy' : (x, y') ∈ M) (hne : y ≠ y') : g M = 0 := by
  unfold g
  rw [Finset.sum_eq_zero]
  intro P hP
  simp only [mem_filter, mem_univ, true_and, Extends] at hP
  exact absurd ((hP (x, y) hy).symm.trans (hP (x, y') hy')) hne

/-- Relabelling the rows of `M` by `σ` multiplies the block value by `sign σ`. -/
theorem g_image_rows (M : Finset (α × α)) (σ : Perm α) :
    g (M.image (Prod.map σ id)) = (Perm.sign σ : ℤ) * g M := by
  have hext : ∀ Q : Perm α, Extends (M.image (Prod.map σ id)) Q ↔ Extends M (Q * σ) := by
    intro Q
    constructor
    · intro h e he; exact h (σ e.1, e.2) (mem_image_of_mem _ he)
    · intro h f hf
      obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      exact h e he
  unfold g
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulRight σ) ?_ ?_
  · intro Q; simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]; exact hext Q
  · intro Q _
    simp only [Equiv.coe_mulRight, Perm.sign_mul, Units.val_mul]
    have : ((Perm.sign σ : ℤ) * (Perm.sign σ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    calc (Perm.sign Q : ℤ) = (Perm.sign Q : ℤ) * ((Perm.sign σ : ℤ) * (Perm.sign σ : ℤ)) := by
          rw [this, mul_one]
      _ = _ := by ring

/-- Swapping two rows of `M` negates the block value. -/
theorem g_swap_rows (M : Finset (α × α)) {x x' : α} (hne : x ≠ x') :
    g (M.image (Prod.map (Equiv.swap x x') id)) = - g M := by
  rw [g_image_rows, Perm.sign_swap hne]; simp

/-- A partial matching of diagonal edges missing at most one row has block value `1`. -/
theorem g_diag {M : Finset (α × α)} (hd : ∀ e ∈ M, e.1 = e.2)
    (hM : Fintype.card α ≤ M.card + 1) : g M = 1 := by
  have hm : IsMatching M := by
    intro e he f hf; rw [hd e he, hd f hf]
  have h1 : Extends M 1 := fun e he => by simp [hd e he]
  have : univ.filter (Extends M) = {1} := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hQ => unique_ext hM hQ h1 hm, fun h => h ▸ h1⟩
  rw [g, this, sum_singleton]; simp

/-- A set of diagonal edges covering every row but at most one has block value `1`. -/
theorem g_diag_of_unique {M : Finset (α × α)} (hd : ∀ e ∈ M, e.1 = e.2)
    (hone : ∀ a b, (∀ e ∈ M, e.1 ≠ a) → (∀ e ∈ M, e.1 ≠ b) → a = b) : g M = 1 := by
  have h1 : Extends M 1 := fun e he => by simp [hd e he]
  have key : ∀ Q : Perm α, Extends M Q → Q = 1 := by
    intro Q hQ
    have fix : ∀ e ∈ M, Q e.1 = e.1 := fun e he => (hQ e he).trans (hd e he).symm
    ext a
    simp only [Perm.coe_one, id_eq]
    by_cases ha : ∃ e ∈ M, e.1 = a
    · obtain ⟨e, he, rfl⟩ := ha; exact fix e he
    · by_contra hne
      have ha' : ∀ e ∈ M, e.1 ≠ a := fun e he h => ha ⟨e, he, h⟩
      have hb : ∃ e ∈ M, e.1 = Q a := by
        by_contra hb
        exact hne (hone a (Q a) ha' (fun e he h => hb ⟨e, he, h⟩)).symm
      obtain ⟨e, he, he1⟩ := hb
      have := fix e he
      rw [he1] at this
      exact hne (Q.injective this)
  have : univ.filter (Extends M) = {1} := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨key Q, fun h => h ▸ h1⟩
  rw [g, this, sum_singleton]; simp

end TheoremP.DetBlock
