module

public import TheoremP.Matching
public import TheoremP.DetBlock
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The functionals `D_{A,C}` for an arbitrary block decomposition (paper Lemmas 4.5–4.6)

**Restatement.** In the paper the blocks come from a standard pair `(A, C)` of tableaux.
Lemmas 4.5 (degree) and 4.6 (annihilation) use only the shape of the decomposition: every
row and column lies in exactly one block or in the spare board, each block is square with a
reference bijection between its rows and columns, and the spare board carries a design.
We prove them for any such decomposition (`Blocks`).  Tableaux enter only in Lemma 4.7 and
Izgarshev's ordering (§4.4).

* `rb v`, `cb w`: the block of a row or column (`none` = spare board).
* `π c`: the reference bijection rows of block `c` ≃ columns of block `c`.  Block `c` is
  read as a square board on its column type, so its value is `DetBlock.g`.
* `sr`, `sc`: the spare rows and columns, identified with `Fin ms`, `Fin ns`.
* The design is a linear functional `φ` on the spare board's matching algebra vanishing on
  the relations `R_T` (Riis's theorem, in the form of `Cited.RiisDesign`, gives one with
  `T = B − 1` and `φ ∅ = 1`).

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.Functional
open Matching

variable {m n : ℕ}

structure Blocks (m n : ℕ) where
  k : ℕ
  rb : Fin m → Option (Fin k)
  cb : Fin n → Option (Fin k)
  π : ∀ c : Fin k, {v // rb v = some c} ≃ {w // cb w = some c}
  ms : ℕ
  ns : ℕ
  sr : {v // rb v = none} ≃ Fin ms
  sc : {w // cb w = none} ≃ Fin ns

/-- The design hypothesis on a functional `φ` on a board's matching algebra: it kills the
relations of size `< T`. -/
def Design {K : Type*} [Field K] {ms ns : ℕ} (φ : Alg K ms ns →ₗ[K] K) (T : ℕ) : Prop :=
  ∀ P w, IsMatching P → P.card < T → Free P w → φ (rho K P w) = 0

namespace Blocks
variable (β : Blocks m n)

/-- The columns of block `c`; block `c` is a square board on this type. -/
abbrev Col (c : Fin β.k) := {w // β.cb w = some c}

/-- An edge is legal if it lies in a block or in the spare board. -/
def Legal (e : E m n) : Prop := β.rb e.1 = β.cb e.2

/-- The part of `M` in block `c`, read on the square board `Col c × Col c`. -/
def blockPart (c : Fin β.k) (M : Finset (E m n)) : Finset (β.Col c × β.Col c) :=
  univ.filter fun xy => (((β.π c).symm xy.1).1, xy.2.1) ∈ M

/-- The part of `M` in the spare board. -/
def sparePart (M : Finset (E m n)) : Finset (E β.ms β.ns) :=
  univ.filter fun xy => ((β.sr.symm xy.1).1, (β.sc.symm xy.2).1) ∈ M

/-- `j = ∑_c (a_c − 1)`, the layer of the functional. -/
def layer : ℕ := ∑ c, (Fintype.card (β.Col c) - 1)

variable {K : Type*} [Field K]

/-- The block factor `∏_c g_c(M ∩ 𝔅_c)`. -/
def blockVal (M : Finset (E m n)) : K := ∏ c, ((DetBlock.g (β.blockPart c M) : ℤ) : K)

/-- `D(M)`: zero if `M` has an illegal edge, else block factor times the design value. -/
def Dval (φ : Alg K β.ms β.ns →ₗ[K] K) (M : Finset (E m n)) : K :=
  if ∀ e ∈ M, β.Legal e then β.blockVal M * φ (bas K (β.sparePart M)) else 0

/-- `D_{A,C}` as a linear functional on the matching algebra. -/
def D (φ : Alg K β.ms β.ns →ₗ[K] K) : Alg K m n →ₗ[K] K :=
  Finsupp.linearCombination K (β.Dval φ)

variable {β}

/-- **Paper Lemma 4.5, block part.** A nonzero value needs at least `a_c − 1` edges in
every block. -/
theorem card_block_of_ne {φ : Alg K β.ms β.ns →ₗ[K] K} {M : Finset (E m n)}
    (h : β.Dval φ M ≠ 0) (c : Fin β.k) :
    Fintype.card (β.Col c) ≤ (β.blockPart c M).card + 1 := by
  by_contra hc
  apply h
  have hg : DetBlock.g (β.blockPart c M) = 0 := DetBlock.vanish_of_card _ (by omega)
  simp only [Dval, blockVal]
  split_ifs
  · rw [Finset.prod_eq_zero (mem_univ c) (by simp [hg]), zero_mul]
  · rfl

lemma card_blockPart (c : Fin β.k) {M : Finset (E m n)} (hl : ∀ e ∈ M, β.Legal e) :
    (β.blockPart c M).card = (M.filter fun e => β.rb e.1 = some c).card := by
  refine Finset.card_bij (fun xy _ => (((β.π c).symm xy.1).1, xy.2.1)) ?_ ?_ ?_
  · intro xy hxy
    simp only [blockPart, mem_filter, mem_univ, true_and] at hxy
    simp only [mem_filter]
    exact ⟨hxy, ((β.π c).symm xy.1).2⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext ((β.π c).symm.injective (Subtype.ext hxy.1)) (Subtype.ext hxy.2)
  · intro e he
    simp only [mem_filter] at he
    have hcb : β.cb e.2 = some c := (hl e he.1) ▸ he.2
    refine ⟨((β.π c) ⟨e.1, he.2⟩, ⟨e.2, hcb⟩), ?_, ?_⟩
    · simp only [blockPart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact he.1
    · simp

lemma card_sparePart {M : Finset (E m n)} (hl : ∀ e ∈ M, β.Legal e) :
    (β.sparePart M).card = (M.filter fun e => β.rb e.1 = none).card := by
  refine Finset.card_bij (fun xy _ => ((β.sr.symm xy.1).1, (β.sc.symm xy.2).1)) ?_ ?_ ?_
  · intro xy hxy
    simp only [sparePart, mem_filter, mem_univ, true_and] at hxy
    simp only [mem_filter]
    exact ⟨hxy, (β.sr.symm xy.1).2⟩
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (β.sr.symm.injective (Subtype.ext hxy.1))
      (β.sc.symm.injective (Subtype.ext hxy.2))
  · intro e he
    simp only [mem_filter] at he
    have hcb : β.cb e.2 = none := (hl e he.1) ▸ he.2
    refine ⟨(β.sr ⟨e.1, he.2⟩, β.sc ⟨e.2, hcb⟩), ?_, ?_⟩
    · simp only [sparePart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact he.1
    · simp

/-- The blocks and the spare board partition a legal `M`. -/
lemma card_split {M : Finset (E m n)} (hl : ∀ e ∈ M, β.Legal e) :
    (β.sparePart M).card + ∑ c, (β.blockPart c M).card = M.card := by
  have hM := Finset.card_eq_sum_card_fiberwise (s := M) (t := (univ : Finset (Option (Fin β.k))))
    (f := fun e => β.rb e.1) (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at hM
  rw [hM, card_sparePart hl, Finset.sum_congr rfl fun c _ => card_blockPart c hl]

/-- **Paper Lemma 4.5.** If `D(M) ≠ 0` then `|M ∩ 𝔖| + j ≤ |M|`; in particular `|M| ≥ j`,
so `D` vanishes on `A_{j−1}`. -/
theorem degree {φ : Alg K β.ms β.ns →ₗ[K] K} {M : Finset (E m n)} (h : β.Dval φ M ≠ 0) :
    (β.sparePart M).card + β.layer ≤ M.card := by
  have hl : ∀ e ∈ M, β.Legal e := by
    by_contra hl; exact h (by rw [Dval, if_neg hl])
  rw [← card_split hl, layer]
  have : ∑ c, (Fintype.card (β.Col c) - 1) ≤ ∑ c, (β.blockPart c M).card :=
    Finset.sum_le_sum fun c _ => by have := card_block_of_ne h c; omega
  omega

/-! ### How the parts change when an edge is added -/

lemma blockPart_insert_same {c : Fin β.k} {v : Fin m} {u : Fin n} (hv : β.rb v = some c)
    (hu : β.cb u = some c) (M : Finset (E m n)) :
    β.blockPart c (insert (v, u) M) =
      insert ((β.π c) ⟨v, hv⟩, (⟨u, hu⟩ : β.Col c)) (β.blockPart c M) := by
  ext ⟨x, y⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
  apply or_congr_left
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Subtype.ext h2⟩
    rw [← Equiv.symm_apply_eq]; exact Subtype.ext h1
  · rintro ⟨rfl, rfl⟩; simp

lemma blockPart_insert_other {c c' : Fin β.k} {v : Fin m} (hv : β.rb v = some c)
    (hne : c' ≠ c) (u : Fin n) (M : Finset (E m n)) :
    β.blockPart c' (insert (v, u) M) = β.blockPart c' M := by
  ext ⟨x, y⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨h1, -⟩
  have := ((β.π c').symm x).2
  rw [h1, hv] at this
  exact absurd (Option.some_injective _ this).symm hne

lemma blockPart_insert_colother {c c' : Fin β.k} {u : Fin n} (hu : β.cb u = some c)
    (hne : c' ≠ c) (v : Fin m) (M : Finset (E m n)) :
    β.blockPart c' (insert (v, u) M) = β.blockPart c' M := by
  ext ⟨x, y⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨-, h2⟩
  have := y.2
  rw [h2, hu] at this
  exact absurd (Option.some_injective _ this).symm hne

lemma blockPart_insert_spare {v : Fin m} (hv : β.rb v = none) (c : Fin β.k) (u : Fin n)
    (M : Finset (E m n)) : β.blockPart c (insert (v, u) M) = β.blockPart c M := by
  ext ⟨x, y⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨h1, -⟩
  have := ((β.π c).symm x).2
  rw [h1, hv] at this
  exact absurd this (by simp)

lemma sparePart_insert_block {v : Fin m} {c : Fin β.k} (hv : β.rb v = some c) (u : Fin n)
    (M : Finset (E m n)) : β.sparePart (insert (v, u) M) = β.sparePart M := by
  ext ⟨x, y⟩
  simp only [sparePart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨h1, -⟩
  have := (β.sr.symm x).2
  rw [h1, hv] at this
  exact absurd this (by simp)

lemma sparePart_insert_colblock {u : Fin n} {c : Fin β.k} (hu : β.cb u = some c) (v : Fin m)
    (M : Finset (E m n)) : β.sparePart (insert (v, u) M) = β.sparePart M := by
  ext ⟨x, y⟩
  simp only [sparePart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨-, h2⟩
  have := (β.sc.symm y).2
  rw [h2, hu] at this
  exact absurd this (by simp)

lemma sparePart_insert_spare {v : Fin m} {u : Fin n} (hv : β.rb v = none)
    (hu : β.cb u = none) (M : Finset (E m n)) :
    β.sparePart (insert (v, u) M) = insert (β.sr ⟨v, hv⟩, β.sc ⟨u, hu⟩) (β.sparePart M) := by
  ext ⟨x, y⟩
  simp only [sparePart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
  apply or_congr_left
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← Equiv.symm_apply_eq]; exact Subtype.ext h1,
      by rw [← Equiv.symm_apply_eq]; exact Subtype.ext h2⟩
  · rintro ⟨rfl, rfl⟩; simp

lemma blockPart_insert_spare_col {u : Fin n} (hu : β.cb u = none) (c : Fin β.k) (v : Fin m)
    (M : Finset (E m n)) : β.blockPart c (insert (v, u) M) = β.blockPart c M := by
  ext ⟨x, y⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    or_iff_right_iff_imp]
  rintro ⟨-, h2⟩
  have := y.2
  rw [h2, hu] at this
  exact absurd this (by simp)

lemma legal_insert {e : E m n} {M : Finset (E m n)} :
    (∀ f ∈ insert e M, β.Legal f) ↔ β.Legal e ∧ ∀ f ∈ M, β.Legal f := by
  simp

/-! ### Matchings and free vertices -/

omit β in
lemma isMatching_insert_iff {M : Finset (E m n)} (hm : IsMatching M) (e : E m n) :
    IsMatching (insert e M) ↔ ∀ f ∈ M, (e.1 = f.1 ↔ e.2 = f.2) := by
  constructor
  · intro h f hf; exact h e (mem_insert_self _ _) f (mem_insert_of_mem hf)
  · intro h a ha b hb
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp
    · exact h b hb
    · have := h a ha
      exact ⟨fun h' => (this.mp h'.symm).symm, fun h' => (this.mpr h'.symm).symm⟩
    · exact hm a ha b hb

omit β in
/-- At a free row `v`, adding `(v, u)` keeps a matching iff `u` is unused. -/
lemma isMatching_insert_row {M : Finset (E m n)} (hm : IsMatching M) {v : Fin m}
    (hf : Free M (.inl v)) (u : Fin n) :
    IsMatching (insert (v, u) M) ↔ ∀ f ∈ M, f.2 ≠ u := by
  rw [isMatching_insert_iff hm]
  refine forall₂_congr fun f hfM => ?_
  have : ¬ v = f.1 := fun h => hf f hfM (by simp [At, h])
  constructor
  · intro h h2; exact this (h.mpr h2.symm)
  · intro h; exact ⟨fun h1 => absurd h1 this, fun h2 => absurd h2.symm h⟩

omit β in
lemma isMatching_insert_col {M : Finset (E m n)} (hm : IsMatching M) {u : Fin n}
    (hf : Free M (.inr u)) (v : Fin m) :
    IsMatching (insert (v, u) M) ↔ ∀ f ∈ M, f.1 ≠ v := by
  rw [isMatching_insert_iff hm]
  refine forall₂_congr fun f hfM => ?_
  have : ¬ u = f.2 := fun h => hf f hfM (by simp [At, h])
  constructor
  · intro h h1; exact this (h.mp h1.symm)
  · intro h; exact ⟨fun h1 => absurd h1.symm h, fun h2 => absurd h2 this⟩

lemma isMatching_sparePart {M : Finset (E m n)} (hm : IsMatching M) :
    IsMatching (β.sparePart M) := by
  intro a ha b hb
  simp only [sparePart, mem_filter, mem_univ, true_and] at ha hb
  have := hm _ ha _ hb
  simp only at this
  constructor
  · intro h; rw [h] at this
    exact β.sc.symm.injective (Subtype.ext (this.mp rfl)) |> fun h' => by simpa using h'
  · intro h; rw [h] at this
    exact β.sr.symm.injective (Subtype.ext (this.mpr rfl)) |> fun h' => by simpa using h'

lemma card_sparePart_le (M : Finset (E m n)) (hl : ∀ e ∈ M, β.Legal e) :
    (β.sparePart M).card ≤ M.card := by
  rw [card_sparePart hl]; exact card_filter_le _ _

/-! ### Values -/

variable {K : Type*} [Field K] (φ : Alg K β.ms β.ns →ₗ[K] K)

lemma D_bas (M : Finset (E m n)) : β.D φ (bas K M) = β.Dval φ M := by
  simp [D, bas, Finsupp.linearCombination_single]

lemma D_xmul (e : E m n) (M : Finset (E m n)) :
    β.D φ (xmul K e (bas K M)) =
      if IsMatching (insert e M) then β.Dval φ (insert e M) else 0 := by
  rw [bas, xmul_single]; split_ifs <;> simp [D, Finsupp.linearCombination_single]

lemma D_rho (M : Finset (E m n)) (w : Vtx m n) :
    β.D φ (rho K M w) = β.Dval φ M - ∑ e ∈ edgesAt w,
      (if IsMatching (insert e M) then β.Dval φ (insert e M) else 0) := by
  simp only [rho, map_sub, map_sum, D_bas, D_xmul]

lemma Dval_of_illegal {M : Finset (E m n)} (h : ¬ ∀ e ∈ M, β.Legal e) : β.Dval φ M = 0 := by
  rw [Dval, if_neg h]

lemma Dval_of_legal {M : Finset (E m n)} (h : ∀ e ∈ M, β.Legal e) :
    β.Dval φ M = β.blockVal M * φ (bas K (β.sparePart M)) := by
  rw [Dval, if_pos h]

omit φ in
lemma blockVal_split (c : Fin β.k) (M : Finset (E m n)) :
    (β.blockVal M : K) = ((DetBlock.g (β.blockPart c M) : ℤ) : K) *
      ∏ c' ∈ univ.erase c, ((DetBlock.g (β.blockPart c' M) : ℤ) : K) := by
  rw [blockVal, Finset.mul_prod_erase univ (fun c' => ((DetBlock.g (β.blockPart c' M) : ℤ) : K))
    (mem_univ c)]

omit φ in
lemma blockVal_insert_same {c : Fin β.k} {v : Fin m} {u : Fin n} (hv : β.rb v = some c)
    (hu : β.cb u = some c) (M : Finset (E m n)) :
    (β.blockVal (insert (v, u) M) : K) =
      ((DetBlock.g (insert ((β.π c) ⟨v, hv⟩, (⟨u, hu⟩ : β.Col c)) (β.blockPart c M)) : ℤ) : K) *
      ∏ c' ∈ univ.erase c, ((DetBlock.g (β.blockPart c' M) : ℤ) : K) := by
  rw [blockVal_split c (insert (v, u) M)]
  have h1 : β.blockPart c (insert (v, u) M) =
      insert ((β.π c) ⟨v, hv⟩, (⟨u, hu⟩ : β.Col c)) (β.blockPart c M) :=
    blockPart_insert_same hv hu M
  have h2 : ∀ c' ∈ univ.erase c, β.blockPart c' (insert (v, u) M) = β.blockPart c' M :=
    fun c' hc' => blockPart_insert_other hv (Finset.ne_of_mem_erase hc') u M
  rw [h1, Finset.prod_congr rfl fun c' hc' => by rw [h2 c' hc']]

omit φ in
lemma blockVal_insert_spare {v : Fin m} (hv : β.rb v = none) (u : Fin n)
    (M : Finset (E m n)) : (β.blockVal (insert (v, u) M) : K) = β.blockVal M := by
  simp only [blockVal, blockPart_insert_spare hv]

omit φ in
/-- Paper Lemma 4.5 from a nonzero block factor alone. -/
theorem degree_of_blockVal {M : Finset (E m n)} (hl : ∀ e ∈ M, β.Legal e)
    (h : (β.blockVal M : K) ≠ 0) : (β.sparePart M).card + β.layer ≤ M.card := by
  rw [← card_split hl, layer]
  have : ∑ c, (Fintype.card (β.Col c) - 1) ≤ ∑ c, (β.blockPart c M).card := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_contra hc
    apply h
    have hg : DetBlock.g (β.blockPart c M) = 0 := DetBlock.vanish_of_card _ (by omega)
    rw [blockVal, Finset.prod_eq_zero (mem_univ c) (by simp [hg])]
  omega

omit β in
lemma sum_edgesAt_row {M : Type*} [AddCommMonoid M] (v : Fin m) (f : E m n → M) :
    ∑ e ∈ edgesAt (.inl v : Vtx m n), f e = ∑ u, f (v, u) := by
  refine Finset.sum_nbij' (fun e => e.2) (fun u => (v, u)) ?_ ?_ ?_ ?_ ?_ <;>
    simp_all [edgesAt, At]

omit β in
lemma sum_edgesAt_col {M : Type*} [AddCommMonoid M] (u : Fin n) (f : E m n → M) :
    ∑ e ∈ edgesAt (.inr u : Vtx m n), f e = ∑ v, f (v, u) := by
  refine Finset.sum_nbij' (fun e => e.1) (fun v => (v, u)) ?_ ?_ ?_ ?_ ?_ <;>
    simp_all [edgesAt, At]

omit β in
/-- A sum over `Fin n` of a function supported on `{u | P u}` is a sum over the subtype. -/
lemma sum_eq_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M] (P : ι → Prop)
    (f : ι → M) (h : ∀ i, ¬ P i → f i = 0) : ∑ i, f i = ∑ i : {i // P i}, f i.1 := by
  rw [← Finset.sum_filter_of_ne (p := P) (fun i _ hi => by by_contra hp; exact hi (h i hp))]
  exact Finset.sum_subtype _ (by simp) f

/-! ### Paper Lemma 4.6: annihilation -/

/-- Row `v` in block `c`. -/
lemma annihilate_row_block {M : Finset (E m n)} (hm : IsMatching M)
    (hl : ∀ e ∈ M, β.Legal e) {v : Fin m} (hf : Free M (.inl v)) {c : Fin β.k}
    (hv : β.rb v = some c) : β.D φ (rho K M (.inl v)) = 0 := by
  rw [D_rho, sum_edgesAt_row, sub_eq_zero]
  set x := (β.π c) ⟨v, hv⟩
  set rest := ∏ c' ∈ univ.erase c, ((DetBlock.g (β.blockPart c' M) : ℤ) : K)
  set sp := φ (bas K (β.sparePart M))
  -- each term
  have hterm : ∀ u, (if IsMatching (insert (v, u) M) then β.Dval φ (insert (v, u) M) else 0) =
      if hu : β.cb u = some c then
        ((DetBlock.g (insert (x, (⟨u, hu⟩ : β.Col c)) (β.blockPart c M)) : ℤ) : K) * rest * sp
      else 0 := by
    intro u
    by_cases hu : β.cb u = some c
    · rw [dif_pos hu]
      have hleg : ∀ f ∈ insert (v, u) M, β.Legal f :=
        legal_insert.mpr ⟨by simp [Legal, hv, hu], hl⟩
      split_ifs with hmi
      · rw [Dval_of_legal φ hleg, blockVal_insert_same hv hu, sparePart_insert_block hv]
      · -- a column clash inside block `c`: the block value vanishes
        obtain ⟨f, hfM, hf2⟩ : ∃ f ∈ M, f.2 = u := by
          by_contra hno; push Not at hno
          exact hmi ((isMatching_insert_row hm hf u).mpr hno)
        have hf1 : f.1 ≠ v := fun h => hf f hfM (by simp [At, h])
        have hrb : β.rb f.1 = some c := (hl f hfM).trans (hf2 ▸ hu)
        have hmem : ((β.π c) ⟨f.1, hrb⟩, (⟨u, hu⟩ : β.Col c)) ∈
            insert (x, (⟨u, hu⟩ : β.Col c)) (β.blockPart c M) := by
          refine mem_insert_of_mem ?_
          simp only [blockPart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
          rw [← hf2]; exact hfM
        have hne : (β.π c) ⟨f.1, hrb⟩ ≠ x := fun h =>
          hf1 (congrArg Subtype.val ((β.π c).injective h))
        rw [DetBlock.g_eq_zero_of_col_clash hmem (mem_insert_self _ _) hne]
        simp
    · rw [dif_neg hu]
      split_ifs with hmi
      · exact Dval_of_illegal φ fun h => hu ((h _ (mem_insert_self _ _)).symm.trans hv)
      · rfl
  rw [Finset.sum_congr rfl fun u _ => hterm u,
    sum_eq_sum_subtype (fun u => β.cb u = some c) _ (fun u hu => dif_neg hu),
    Finset.sum_congr rfl fun (i : {u // β.cb u = some c}) _ => dif_pos i.2]
  rw [← Finset.sum_mul, ← Finset.sum_mul, Dval_of_legal φ hl, blockVal_split c]
  congr 2
  rw [DetBlock.extension_row (β.blockPart c M) x]
  push_cast
  convert rfl

/-- Column `u` in block `c`. -/
lemma annihilate_col_block {M : Finset (E m n)} (hm : IsMatching M)
    (hl : ∀ e ∈ M, β.Legal e) {u : Fin n} (hf : Free M (.inr u)) {c : Fin β.k}
    (hu : β.cb u = some c) : β.D φ (rho K M (.inr u)) = 0 := by
  rw [D_rho, sum_edgesAt_col, sub_eq_zero]
  set y : β.Col c := ⟨u, hu⟩
  set rest := ∏ c' ∈ univ.erase c, ((DetBlock.g (β.blockPart c' M) : ℤ) : K)
  set sp := φ (bas K (β.sparePart M))
  have hterm : ∀ v, (if IsMatching (insert (v, u) M) then β.Dval φ (insert (v, u) M) else 0) =
      if hv : β.rb v = some c then
        ((DetBlock.g (insert ((β.π c) ⟨v, hv⟩, y) (β.blockPart c M)) : ℤ) : K) * rest * sp
      else 0 := by
    intro v
    by_cases hv : β.rb v = some c
    · rw [dif_pos hv]
      have hleg : ∀ f ∈ insert (v, u) M, β.Legal f :=
        legal_insert.mpr ⟨by simp [Legal, hv, hu], hl⟩
      split_ifs with hmi
      · rw [Dval_of_legal φ hleg, blockVal_insert_same hv hu, sparePart_insert_block hv]
      · obtain ⟨f, hfM, hf1⟩ : ∃ f ∈ M, f.1 = v := by
          by_contra hno; push Not at hno
          exact hmi ((isMatching_insert_col hm hf v).mpr hno)
        have hf2 : f.2 ≠ u := fun h => hf f hfM (by simp [At, h])
        have hcb : β.cb f.2 = some c := (hl f hfM).symm.trans (hf1 ▸ hv)
        have hmem : ((β.π c) ⟨v, hv⟩, (⟨f.2, hcb⟩ : β.Col c)) ∈
            insert ((β.π c) ⟨v, hv⟩, y) (β.blockPart c M) := by
          refine mem_insert_of_mem ?_
          simp only [blockPart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
          rw [← hf1]; exact hfM
        have hne : (⟨f.2, hcb⟩ : β.Col c) ≠ y := fun h => hf2 (congrArg Subtype.val h)
        rw [DetBlock.g_eq_zero_of_row_clash hmem (mem_insert_self _ _) hne]
        simp
    · rw [dif_neg hv]
      split_ifs with hmi
      · exact Dval_of_illegal φ fun h => hv ((h _ (mem_insert_self _ _)).trans hu)
      · rfl
  rw [Finset.sum_congr rfl fun v _ => hterm v,
    sum_eq_sum_subtype (fun v => β.rb v = some c) _ (fun v hv => dif_neg hv),
    Finset.sum_congr rfl fun (i : {v // β.rb v = some c}) _ => dif_pos i.2]
  rw [← Finset.sum_mul, ← Finset.sum_mul, Dval_of_legal φ hl, blockVal_split c]
  congr 2
  rw [DetBlock.extension_col (β.blockPart c M) y]
  push_cast
  refine (Fintype.sum_equiv (β.π c).symm
    (fun x => ((DetBlock.g (insert (x, y) (β.blockPart c M)) : ℤ) : K))
    (fun i => ((DetBlock.g (insert ((β.π c) i, y) (β.blockPart c M)) : ℤ) : K))
    (fun x => by simp)).trans ?_
  convert rfl

omit φ in
lemma mem_sparePart {M : Finset (E m n)} {xy : E β.ms β.ns} :
    xy ∈ β.sparePart M ↔ ((β.sr.symm xy.1).1, (β.sc.symm xy.2).1) ∈ M := by
  simp [sparePart]

omit φ in
lemma free_sparePart_row {M : Finset (E m n)} {v : Fin m} (hf : Free M (.inl v))
    (hv : β.rb v = none) : Free (β.sparePart M) (.inl (β.sr ⟨v, hv⟩)) := by
  intro f hfP hat
  simp only [At] at hat
  rw [mem_sparePart, hat, Equiv.symm_apply_apply] at hfP
  exact hf _ hfP (by simp [At])

omit φ in
lemma free_sparePart_col {M : Finset (E m n)} {u : Fin n} (hf : Free M (.inr u))
    (hu : β.cb u = none) : Free (β.sparePart M) (.inr (β.sc ⟨u, hu⟩)) := by
  intro f hfP hat
  simp only [At] at hat
  rw [mem_sparePart, hat, Equiv.symm_apply_apply] at hfP
  exact hf _ hfP (by simp [At])

omit φ in
lemma isMatching_insert_spare_row {M : Finset (E m n)} (hm : IsMatching M)
    (hl : ∀ e ∈ M, β.Legal e) {v : Fin m} (hf : Free M (.inl v)) (hv : β.rb v = none)
    {u : Fin n} (hu : β.cb u = none) :
    IsMatching (insert (v, u) M) ↔
      IsMatching (insert (β.sr ⟨v, hv⟩, β.sc ⟨u, hu⟩) (β.sparePart M)) := by
  rw [isMatching_insert_row hm hf, isMatching_insert_row (isMatching_sparePart hm)
    (free_sparePart_row hf hv)]
  constructor
  · intro h f' hf' h2
    rw [mem_sparePart, h2, Equiv.symm_apply_apply] at hf'
    exact h _ hf' rfl
  · intro h f hfM h2
    have hrb : β.rb f.1 = none := (hl f hfM).trans (h2 ▸ hu)
    refine h (β.sr ⟨f.1, hrb⟩, β.sc ⟨u, hu⟩) ?_ rfl
    rw [mem_sparePart]; simp only [Equiv.symm_apply_apply]; rw [← h2]; exact hfM

omit φ in
lemma isMatching_insert_spare_col {M : Finset (E m n)} (hm : IsMatching M)
    (hl : ∀ e ∈ M, β.Legal e) {u : Fin n} (hf : Free M (.inr u)) (hu : β.cb u = none)
    {v : Fin m} (hv : β.rb v = none) :
    IsMatching (insert (v, u) M) ↔
      IsMatching (insert (β.sr ⟨v, hv⟩, β.sc ⟨u, hu⟩) (β.sparePart M)) := by
  rw [isMatching_insert_col hm hf, isMatching_insert_col (isMatching_sparePart hm)
    (free_sparePart_col hf hu)]
  constructor
  · intro h f' hf' h1
    rw [mem_sparePart, h1, Equiv.symm_apply_apply] at hf'
    exact h _ hf' rfl
  · intro h f hfM h1
    have hcb : β.cb f.2 = none := (hl f hfM).symm.trans (h1 ▸ hv)
    refine h (β.sr ⟨v, hv⟩, β.sc ⟨f.2, hcb⟩) ?_ rfl
    rw [mem_sparePart]; simp only [Equiv.symm_apply_apply]; rw [← h1]; exact hfM

/-- Row `v` in the spare board. -/
lemma annihilate_row_spare {T : ℕ} (hφ : Design φ T) {M : Finset (E m n)}
    (hm : IsMatching M) (hl : ∀ e ∈ M, β.Legal e) (hc : M.card < β.layer + T)
    {v : Fin m} (hf : Free M (.inl v)) (hv : β.rb v = none) :
    β.D φ (rho K M (.inl v)) = 0 := by
  rw [D_rho, sum_edgesAt_row, sub_eq_zero]
  set x := β.sr ⟨v, hv⟩
  set P := β.sparePart M
  set bv : K := β.blockVal M
  have hterm : ∀ u, (if IsMatching (insert (v, u) M) then β.Dval φ (insert (v, u) M) else 0) =
      if hu : β.cb u = none then bv * φ (xmul K (x, β.sc ⟨u, hu⟩) (bas K P)) else 0 := by
    intro u
    by_cases hu : β.cb u = none
    · rw [dif_pos hu, bas, xmul_single, ← isMatching_insert_spare_row hm hl hf hv hu]
      have hleg : ∀ f ∈ insert (v, u) M, β.Legal f :=
        legal_insert.mpr ⟨by simp [Legal, hv, hu], hl⟩
      split_ifs
      · rw [Dval_of_legal φ hleg, blockVal_insert_spare hv, sparePart_insert_spare hv hu]
      · simp
    · rw [dif_neg hu]
      split_ifs
      · exact Dval_of_illegal φ fun h => hu ((h _ (mem_insert_self _ _)).symm.trans hv)
      · rfl
  rw [Finset.sum_congr rfl fun u _ => hterm u,
    sum_eq_sum_subtype (fun u => β.cb u = none) _ (fun u hu => dif_neg hu),
    Finset.sum_congr rfl fun (i : {u // β.cb u = none}) _ => dif_pos i.2,
    ← Finset.mul_sum, Dval_of_legal φ hl]
  by_cases hb : bv = 0
  · have hb' : (β.blockVal M : K) = 0 := hb
    simp [hb', hb]
  congr 1
  have hdeg : P.card + β.layer ≤ M.card := degree_of_blockVal hl hb
  have hrel := hφ P (.inl x) (isMatching_sparePart hm) (by omega) (free_sparePart_row hf hv)
  rw [rho, map_sub, sub_eq_zero, map_sum, sum_edgesAt_row] at hrel
  rw [hrel]
  refine (Fintype.sum_equiv β.sc.symm _ (fun i : {u // β.cb u = none} =>
    φ (xmul K (x, β.sc ⟨i.1, i.2⟩) (bas K P))) (fun y => by simp)).trans ?_
  convert rfl

/-- Column `u` in the spare board. -/
lemma annihilate_col_spare {T : ℕ} (hφ : Design φ T) {M : Finset (E m n)}
    (hm : IsMatching M) (hl : ∀ e ∈ M, β.Legal e) (hc : M.card < β.layer + T)
    {u : Fin n} (hf : Free M (.inr u)) (hu : β.cb u = none) :
    β.D φ (rho K M (.inr u)) = 0 := by
  rw [D_rho, sum_edgesAt_col, sub_eq_zero]
  set y := β.sc ⟨u, hu⟩
  set P := β.sparePart M
  set bv : K := β.blockVal M
  have hterm : ∀ v, (if IsMatching (insert (v, u) M) then β.Dval φ (insert (v, u) M) else 0) =
      if hv : β.rb v = none then bv * φ (xmul K (β.sr ⟨v, hv⟩, y) (bas K P)) else 0 := by
    intro v
    by_cases hv : β.rb v = none
    · rw [dif_pos hv, bas, xmul_single, ← isMatching_insert_spare_col hm hl hf hu hv]
      have hleg : ∀ f ∈ insert (v, u) M, β.Legal f :=
        legal_insert.mpr ⟨by simp [Legal, hv, hu], hl⟩
      split_ifs
      · rw [Dval_of_legal φ hleg, blockVal_insert_spare hv, sparePart_insert_spare hv hu]
      · simp
    · rw [dif_neg hv]
      split_ifs
      · exact Dval_of_illegal φ fun h => hv ((h _ (mem_insert_self _ _)).trans hu)
      · rfl
  rw [Finset.sum_congr rfl fun v _ => hterm v,
    sum_eq_sum_subtype (fun v => β.rb v = none) _ (fun v hv => dif_neg hv),
    Finset.sum_congr rfl fun (i : {v // β.rb v = none}) _ => dif_pos i.2,
    ← Finset.mul_sum, Dval_of_legal φ hl]
  by_cases hb : bv = 0
  · have hb' : (β.blockVal M : K) = 0 := hb
    simp [hb', hb]
  congr 1
  have hdeg : P.card + β.layer ≤ M.card := degree_of_blockVal hl hb
  have hrel := hφ P (.inr y) (isMatching_sparePart hm) (by omega) (free_sparePart_col hf hu)
  rw [rho, map_sub, sub_eq_zero, map_sum, sum_edgesAt_col] at hrel
  rw [hrel]
  refine (Fintype.sum_equiv β.sr.symm _ (fun i : {v // β.rb v = none} =>
    φ (xmul K (β.sr ⟨i.1, i.2⟩, y) (bas K P))) (fun x => by simp)).trans ?_
  convert rfl

/-- **Paper Lemma 4.6 (annihilation), for any block decomposition.** If the spare design
kills the spare relations of size `< T` and `t ≤ j + T`, then `D` kills every relation
`ρ_{M,w}` with `|M| < t`; that is, `D` vanishes on `R_t`. -/
theorem annihilate {T t : ℕ} (hφ : Design φ T) (ht : t ≤ β.layer + T) :
    R K (m := m) (n := n) t ≤ LinearMap.ker (β.D φ) := by
  rw [R, Submodule.span_le]
  rintro _ ⟨M, w, hm, hc, hf, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  by_cases hl : ∀ e ∈ M, β.Legal e
  · rcases w with v | u
    · rcases hv : β.rb v with _ | c
      · exact annihilate_row_spare φ hφ hm hl (by omega) hf hv
      · exact annihilate_row_block φ hm hl hf hv
    · rcases hu : β.cb u with _ | c
      · exact annihilate_col_spare φ hφ hm hl (by omega) hf hu
      · exact annihilate_col_block φ hm hl hf hu
  · -- an illegal edge survives in every term
    rw [D_rho, Dval_of_illegal φ hl, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs
    · exact Dval_of_illegal φ fun h => hl fun f hf => h f (mem_insert_of_mem hf)
    · rfl

/-- **Paper Lemma 4.5, linear form.** `D` vanishes on `A_{j−1}`. -/
theorem vanish_below (j' : ℕ) (hj : j' < β.layer) :
    A K (m := m) (n := n) j' ≤ LinearMap.ker (β.D φ) := by
  rw [A, Submodule.span_le]
  rintro _ ⟨M, -, hc, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, D_bas]
  by_contra h
  have := degree h
  omega

end Blocks
end TheoremP.Functional
