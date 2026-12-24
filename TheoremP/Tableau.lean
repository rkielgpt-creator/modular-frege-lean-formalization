module

public import TheoremP.Words
public import TheoremP.Functional
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Basic

@[expose] public section

/-!
# Standard pairs, their block decompositions, the products `P`, and Lemma 4.7

Board `(n+B) × n`, layer `j`, `r = n − j`.  A *good standard pair* `(A, C)` is a standard
tableau `A` of shape `(r+B, λ)` on the row labels and `C` of shape `(r, λ)` on the column
labels, `λ ⊢ j`, with `r − λ₁ ≥ 2(B − 1)`; both are stored as lattice words (`Words.lean`).

* **Blocks** (paper §4.2).  For `c < λ₁`, block `c` is (labels in column `c` of `A`,
  labels in column `c` of `C`); the reference bijection `π_c` pairs the labels in the same
  cell.  The rest of row `0` is the spare board, `(r+B−λ₁) × (r−λ₁)`.
* **Products.**  `P_{(A,C)} = ∏_{tail rows i} [A_i | C_i]`, the sum of all perfect matchings
  between the labels of row `i` of `A` and of `C`, multiplied over the tail rows `i ≥ 1`.
* **Lemma 4.7 (ours)**: `D_k(P_i)`, for any design value with `φ(∅) = 1`, is `1` on the
  diagonal, and vanishes off-diagonal unless `Support k i`.  The diagonal is direct; the
  off-diagonal part is a sign-reversing involution that swaps two row labels lying in one
  tail row of `i` and one block of `k`.
* **Izgarshev §4.4 (cited)** is the statement that `Support` is compatible with the order
  `key` (shapes in decreasing lexicographic order, then row words in increasing order); it
  is `IzgarshevOrder` in `Cited.lean`.  The definitions here mirror `checks/ordering_check.py`,
  which tested it with no failure.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

/-! ### Relabelling rows inside a block (general block decompositions) -/

namespace TheoremP.Functional.Blocks
open Matching
variable {m n : ℕ} (β : Blocks m n)

lemma blockPart_image (c : Fin β.k) (τ : Equiv.Perm (Fin m)) (τc : Equiv.Perm (β.Col c))
    (h : ∀ a, ((β.π c).symm (τc a)).1 = τ ((β.π c).symm a).1) (T : Finset (E m n)) :
    β.blockPart c (T.image (Prod.map τ id)) = (β.blockPart c T).image (Prod.map τc id) := by
  ext ⟨a, b⟩
  simp only [blockPart, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.map_apply,
    id_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨v, u, hT, hv, rfl⟩
    refine ⟨τc.symm a, b, ?_, by simp, rfl⟩
    have : ((β.π c).symm (τc.symm a)).1 = v := by
      apply τ.injective; rw [← h, Equiv.apply_symm_apply, hv]
    rw [this]; exact hT
  · rintro ⟨a', b', hT, rfl, rfl⟩
    exact ⟨_, _, hT, (h a').symm, rfl⟩

lemma sparePart_image (τ : Equiv.Perm (Fin m)) (hτ : ∀ v, β.rb v = none → τ v = v)
    (T : Finset (E m n)) : β.sparePart (T.image (Prod.map τ id)) = β.sparePart T := by
  ext ⟨a, b⟩
  simp only [sparePart, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.map_apply,
    id_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨v, u, hT, hv, rfl⟩
    have : v = (β.sr.symm a).1 :=
      τ.injective (hv.trans (hτ _ (β.sr.symm a).2).symm)
    rw [← this]; exact hT
  · intro hT; exact ⟨_, _, hT, hτ _ (β.sr.symm a).2, rfl⟩

lemma legal_image (τ : Equiv.Perm (Fin m)) (hτ : ∀ v, β.rb (τ v) = β.rb v)
    (T : Finset (E m n)) :
    (∀ e ∈ T.image (Prod.map τ id), β.Legal e) ↔ ∀ e ∈ T, β.Legal e := by
  simp only [Finset.forall_mem_image, Legal]
  exact forall₂_congr fun e _ => by simp [hτ]

lemma swap_subtype_val {α : Type*} [DecidableEq α] {p : α → Prop} (a b z : Subtype p) :
    (Equiv.swap a b z).1 = Equiv.swap a.1 b.1 z.1 := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Subtype.ext_iff]

/-- Swapping two row labels of one block negates `D`. -/
theorem Dval_swap {K : Type*} [Field K] (φ : Alg K β.ms β.ns →ₗ[K] K) {x x' : Fin m}
    (hne : x ≠ x') {c : Fin β.k} (hx : β.rb x = some c) (hx' : β.rb x' = some c)
    (T : Finset (E m n)) :
    β.Dval φ (T.image (Prod.map (Equiv.swap x x') id)) = - β.Dval φ T := by
  set τ := Equiv.swap x x'
  have hτrb : ∀ v, β.rb (τ v) = β.rb v := by
    intro v; simp only [τ, Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp_all
  by_cases hl : ∀ e ∈ T, β.Legal e
  · rw [Dval_of_legal φ ((β.legal_image τ hτrb T).mpr hl), Dval_of_legal φ hl,
      β.sparePart_image τ (fun v hv => Equiv.swap_apply_of_ne_of_ne
        (fun h => by rw [h, hx] at hv; exact absurd hv (by simp))
        (fun h => by rw [h, hx'] at hv; exact absurd hv (by simp))) T]
    have key : ∀ c', ((DetBlock.g (β.blockPart c' (T.image (Prod.map τ id))) : ℤ) : K) =
        (if c = c' then -1 else 1) * ((DetBlock.g (β.blockPart c' T) : ℤ) : K) := by
      intro c'
      by_cases hc : c = c'
      · subst hc
        let xs : {v // β.rb v = some c} := ⟨x, hx⟩
        let xs' : {v // β.rb v = some c} := ⟨x', hx'⟩
        have hxs : xs ≠ xs' := fun h => hne (congrArg Subtype.val h)
        rw [β.blockPart_image c τ ((β.π c).permCongr (Equiv.swap xs xs')) ?_ T,
          DetBlock.g_image_rows, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_swap hxs]
        · simp
        · intro a
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, swap_subtype_val]
      · rw [β.blockPart_image c' τ 1 ?_ T]
        · simp [hc]
        · intro a
          have hv := ((β.π c').symm a).2
          simp only [Equiv.Perm.coe_one, id_eq]
          refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
          · intro h; rw [h, hx] at hv; exact hc (Option.some.inj hv)
          · intro h; rw [h, hx'] at hv; exact hc (Option.some.inj hv)
    unfold blockVal
    rw [prod_congr rfl fun c' _ => key c', prod_mul_distrib, prod_ite_eq]
    simp
  · rw [Dval_of_illegal φ (by rwa [β.legal_image τ hτrb T]), Dval_of_illegal φ hl, neg_zero]

end TheoremP.Functional.Blocks

namespace TheoremP.Tableau
open Words Matching Functional

set_option linter.unusedSectionVars false

/-- `(A, C)` is a good standard pair at layer `j` on the `(n+B) × n` board. -/
def IsGoodPair (n B j : ℕ) (wA : Fin (n + B) → ℕ) (wC : Fin n → ℕ) : Prop :=
  j ≤ n ∧ Lattice wA ∧ Lattice wC ∧ (∀ ρ, ρ ≠ 0 → content wA ρ = content wC ρ) ∧
    content wC 0 = n - j ∧ content wA 0 = n - j + B ∧ content wC 1 + 2 * (B - 1) ≤ n - j

/-- The good standard pairs (rows indexed below `n + 1`, which loses nothing: a tail of `j ≤ n`
cells has at most `n` rows). -/
def GoodPair (n B j : ℕ) : Type :=
  {v : (Fin (n + B) → Fin (n + 1)) × (Fin n → Fin (n + 1)) //
    IsGoodPair n B j (fun x => (v.1 x : ℕ)) (fun y => (v.2 y : ℕ))}

instance (n B j : ℕ) : Fintype (GoodPair n B j) := by unfold GoodPair; infer_instance

namespace GoodPair
variable {n B j : ℕ} (i : GoodPair n B j)

/-- The row word of `A`. -/
def wA : Fin (n + B) → ℕ := fun x => (i.1.1 x : ℕ)
/-- The row word of `C`. -/
def wC : Fin n → ℕ := fun y => (i.1.2 y : ℕ)
/-- `λ₁`, the number of blocks. -/
def lam1 : ℕ := content i.wC 1
abbrev colA (x : Fin (n + B)) : ℕ := col i.wA x
abbrev colC (y : Fin n) : ℕ := col i.wC y

lemma colA_inj {x x' : Fin (n + B)} (h : i.wA x = i.wA x') (hc : i.colA x = i.colA x') :
    x = x' := col_inj h hc
lemma colC_inj {y y' : Fin n} (h : i.wC y = i.wC y') (hc : i.colC y = i.colC y') :
    y = y' := col_inj h hc

lemma hjn (i : GoodPair n B j) : j ≤ n := i.2.1
lemma latA : Lattice i.wA := i.2.2.1
lemma latC : Lattice i.wC := i.2.2.2.1
lemma cont_eq {ρ : ℕ} (h : ρ ≠ 0) : content i.wA ρ = content i.wC ρ := i.2.2.2.2.1 ρ h
lemma cont0C : content i.wC 0 = n - j := i.2.2.2.2.2.1
lemma cont0A : content i.wA 0 = n - j + B := i.2.2.2.2.2.2.1
lemma good : i.lam1 + 2 * (B - 1) ≤ n - j := i.2.2.2.2.2.2.2

lemma lam1_le : i.lam1 ≤ n - j := le_trans (Nat.le_add_right _ _) i.good

lemma colC_lt {y : Fin n} (hy : i.wC y ≠ 0) : i.colC y < i.lam1 :=
  (col_lt_content y).trans_le (content_le_of_le i.latC (Nat.one_le_iff_ne_zero.mpr hy))

lemma colA_lt {x : Fin (n + B)} (hx : i.wA x ≠ 0) : i.colA x < i.lam1 := by
  have := col_lt_content (w := i.wA) x
  rw [i.cont_eq hx] at this
  exact this.trans_le (content_le_of_le i.latC (Nat.one_le_iff_ne_zero.mpr hx))

/-- For `c < λ₁`, column `c` has the same rows in `A` and in `C`. -/
lemma hcont {c : ℕ} (hc : c < i.lam1) (ρ : ℕ) :
    c < content i.wA ρ ↔ c < content i.wC ρ := by
  by_cases h : ρ = 0
  · subst h; rw [i.cont0A, i.cont0C]; have := i.lam1_le; constructor <;> intro <;> omega
  · rw [i.cont_eq h]

/-! ### The blocks -/

/-- The block of a row label: its column in `A`, if `< λ₁`. -/
def rb (x : Fin (n + B)) : Option (Fin i.lam1) :=
  if h : i.colA x < i.lam1 then some ⟨_, h⟩ else none

/-- The block of a column label: its column in `C`, if `< λ₁`. -/
def cb (y : Fin n) : Option (Fin i.lam1) :=
  if h : i.colC y < i.lam1 then some ⟨_, h⟩ else none

lemma rb_eq_some {x : Fin (n + B)} {c : Fin i.lam1} : i.rb x = some c ↔ i.colA x = c := by
  unfold rb; split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [false_iff]; intro e; exact h (e ▸ c.2)

lemma cb_eq_some {y : Fin n} {c : Fin i.lam1} : i.cb y = some c ↔ i.colC y = c := by
  unfold cb; split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [false_iff]; intro e; exact h (e ▸ c.2)

lemma rb_eq_none {x : Fin (n + B)} : i.rb x = none ↔ i.lam1 ≤ i.colA x := by
  unfold rb; split_ifs with h <;> simp <;> omega

lemma cb_eq_none {y : Fin n} : i.cb y = none ↔ i.lam1 ≤ i.colC y := by
  unfold cb; split_ifs with h <;> simp <;> omega

/-- `π_c`: rows of block `c` ≃ columns of block `c`, through the common cell. -/
def blockEquiv (c : Fin i.lam1) : {x // i.rb x = some c} ≃ {y // i.cb y = some c} :=
  (Equiv.subtypeEquivRight fun _ => i.rb_eq_some).trans <|
    (rowEquiv i.wA c).trans <|
      (Equiv.subtypeEquivRight (i.hcont c.2)).trans <|
        (rowEquiv i.wC c).symm.trans (Equiv.subtypeEquivRight fun _ => i.cb_eq_some).symm

lemma rowEquiv_symm_w {N : ℕ} (w : Fin N → ℕ) (c : ℕ) (r : {ρ : ℕ // c < content w ρ}) :
    w ((rowEquiv w c).symm r).1 = r.1 := by
  exact congrArg Subtype.val ((rowEquiv w c).apply_symm_apply r)

lemma blockEquiv_wC (c : Fin i.lam1) (x : {x // i.rb x = some c}) :
    i.wC (i.blockEquiv c x).1 = i.wA x.1 := by
  simp only [blockEquiv, Equiv.trans_apply]
  exact rowEquiv_symm_w _ _ _

lemma blockEquiv_colC (c : Fin i.lam1) (x : {x // i.rb x = some c}) :
    i.colC (i.blockEquiv c x).1 = c := (i.cb_eq_some).mp (i.blockEquiv c x).2

lemma colA_of_rb {c : Fin i.lam1} (x : {x // i.rb x = some c}) : i.colA x.1 = c :=
  i.rb_eq_some.mp x.2

/-- The block decomposition of the pair. -/
def blocks : Blocks (n + B) n where
  k := i.lam1
  rb := i.rb
  cb := i.cb
  π := i.blockEquiv
  ms := Fintype.card {x // i.rb x = none}
  ns := Fintype.card {y // i.cb y = none}
  sr := Fintype.equivFin _
  sc := Fintype.equivFin _

/-! ### Counting -/

lemma card_tailC : (univ.filter fun y : Fin n => i.wC y ≠ 0).card = j := by
  show (univ.filter fun y : Fin n => ¬ i.wC y = 0).card = j
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun y => i.wC y = 0)
  have h0 : (univ.filter fun y : Fin n => i.wC y = 0).card = n - j := i.cont0C
  simp only [card_univ, Fintype.card_fin] at h
  have := i.hjn
  omega

lemma card_tailA : (univ.filter fun x : Fin (n + B) => i.wA x ≠ 0).card = j := by
  show (univ.filter fun x : Fin (n + B) => ¬ i.wA x = 0).card = j
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + B))))
    (fun x => i.wA x = 0)
  have h0 : (univ.filter fun x : Fin (n + B) => i.wA x = 0).card = n - j + B := i.cont0A
  simp only [card_univ, Fintype.card_fin] at h
  have := i.hjn
  omega

lemma card_colC_lt : (univ.filter fun y : Fin n => i.colC y < i.lam1).card = i.lam1 + j := by
  rw [← card_filter_add_card_filter_not (fun y => i.wC y = 0), filter_filter,
    filter_filter]
  have h1 := card_row_col_lt i.wC 0 i.lam1
  rw [i.cont0C, min_eq_right i.lam1_le] at h1
  have h2 : (univ.filter fun y : Fin n => i.colC y < i.lam1 ∧ ¬ i.wC y = 0) =
      univ.filter fun y => i.wC y ≠ 0 := by
    ext y; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨i.colC_lt h, h⟩⟩
  have e : (univ.filter fun y : Fin n => i.colC y < i.lam1 ∧ i.wC y = 0) =
      univ.filter fun y => i.wC y = 0 ∧ col i.wC y < i.lam1 := by
    ext y; simp [and_comm]
  rw [h2, i.card_tailC, e, h1]

lemma card_colA_lt :
    (univ.filter fun x : Fin (n + B) => i.colA x < i.lam1).card = i.lam1 + j := by
  rw [← card_filter_add_card_filter_not (fun x => i.wA x = 0), filter_filter,
    filter_filter]
  have h1 := card_row_col_lt i.wA 0 i.lam1
  rw [i.cont0A, min_eq_right (i.lam1_le.trans (Nat.le_add_right _ _))] at h1
  have h2 : (univ.filter fun x : Fin (n + B) => i.colA x < i.lam1 ∧ ¬ i.wA x = 0) =
      univ.filter fun x => i.wA x ≠ 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨i.colA_lt h, h⟩⟩
  have e : (univ.filter fun x : Fin (n + B) => i.colA x < i.lam1 ∧ i.wA x = 0) =
      univ.filter fun x => i.wA x = 0 ∧ col i.wA x < i.lam1 := by
    ext x; simp [and_comm]
  rw [h2, i.card_tailA, e, h1]

lemma blocks_ns : i.blocks.ns = n - (i.lam1 + j) := by
  show Fintype.card {y // i.cb y = none} = _
  rw [Fintype.card_subtype, ← i.card_colC_lt]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun y => i.colC y < i.lam1)
  simp only [card_univ, Fintype.card_fin] at h
  have : (univ.filter fun y => i.cb y = none) = univ.filter fun y => ¬ i.colC y < i.lam1 := by
    ext y; simp [i.cb_eq_none]
  rw [this]; omega

lemma blocks_ms : i.blocks.ms = n + B - (i.lam1 + j) := by
  show Fintype.card {x // i.rb x = none} = _
  rw [Fintype.card_subtype, ← i.card_colA_lt]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + B))))
    (fun x => i.colA x < i.lam1)
  simp only [card_univ, Fintype.card_fin] at h
  have : (univ.filter fun x => i.rb x = none) = univ.filter fun x => ¬ i.colA x < i.lam1 := by
    ext x; simp [i.rb_eq_none]
  rw [this]; omega

lemma blocks_ms_eq : i.blocks.ms = i.blocks.ns + B := by
  rw [i.blocks_ms, i.blocks_ns]; have := i.lam1_le; have := i.hjn; omega

lemma blocks_ns_ge : 2 * (B - 1) ≤ i.blocks.ns := by
  rw [i.blocks_ns]; have := i.good; have := i.hjn; omega

lemma card_col (c : Fin i.lam1) :
    Fintype.card (i.blocks.Col c) = (univ.filter fun y : Fin n => i.colC y = c).card := by
  show Fintype.card {y // i.cb y = some c} = _
  rw [Fintype.card_subtype]; congr 1; ext y; simp [i.cb_eq_some]

lemma blocks_layer : i.blocks.layer = j := by
  unfold Blocks.layer
  have hpos : ∀ c : Fin i.lam1, 1 ≤ Fintype.card (i.blocks.Col c) := by
    intro c
    obtain ⟨y, hy, hc⟩ := col_surj (w := i.wC) (ρ := 0) (c := c)
      (by rw [i.cont0C]; exact c.2.trans_le i.lam1_le)
    rw [i.card_col]
    exact card_pos.mpr ⟨y, by simp [hc]⟩
  rw [sum_tsub_distrib (s := univ) (f := fun c => Fintype.card (i.blocks.Col c))
    (g := fun _ => 1) fun c _ => hpos c]
  have hsum : ∑ c : Fin i.lam1, Fintype.card (i.blocks.Col c) = i.lam1 + j := by
    simp_rw [i.card_col]
    rw [← i.card_colC_lt, card_eq_sum_card_fiberwise
      (f := fun y => i.colC y) (t := range i.lam1) (fun y hy => by simpa using hy),
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun c _ => ?_
    congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ c.2, h⟩, fun h => h.2⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have e : ∑ x : Fin i.blocks.k, Fintype.card (i.blocks.Col x) = i.lam1 + j := hsum
  have hk : i.blocks.k = i.lam1 := rfl
  omega

/-! ### The products `P` -/

/-- `T` is a term of `P_i`: a perfect matching of the tail labels of `A` with those of `C`,
inside each tail row. -/
def IsTerm (T : Finset (E (n + B) n)) : Prop :=
  (∀ e ∈ T, i.wA e.1 ≠ 0 ∧ i.wA e.1 = i.wC e.2) ∧ IsMatching T ∧
    (∀ x, i.wA x ≠ 0 → ∃ y, (x, y) ∈ T) ∧ (∀ y, i.wC y ≠ 0 → ∃ x, (x, y) ∈ T)

/-- The terms of `P_i`. -/
def terms : Finset (Finset (E (n + B) n)) := univ.filter i.IsTerm

/-- `P_i = ∏_{tail rows} [A_ρ | C_ρ]`, expanded: the sum of its terms (all coefficients `1`). -/
def P (K : Type*) [Field K] : Alg K (n + B) n := ∑ T ∈ i.terms, bas K T

lemma term_card_le {T : Finset (E (n + B) n)} (hT : i.IsTerm T) : T.card ≤ j := by
  rw [← i.card_tailA, ← card_image_of_injOn (f := Prod.fst) ?_]
  · refine card_le_card fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    simpa using (hT.1 e he).1
  · intro e he f hf h; exact Prod.ext h ((hT.2.1 e he f hf).mp h)

/-- `P_i ∈ A_j`. -/
lemma P_mem (K : Type*) [Field K] : i.P K ∈ A K j :=
  Submodule.sum_mem _ fun T hT => Submodule.subset_span
    ⟨T, (mem_filter.mp hT).2.2.1, i.term_card_le (mem_filter.mp hT).2, rfl⟩

/-! ### The diagonal: `D_i(P_i) = 1` -/

/-- The term of `P_i` that joins the labels in the same cell. -/
def T0 : Finset (E (n + B) n) :=
  univ.filter fun e => i.wA e.1 ≠ 0 ∧ i.wA e.1 = i.wC e.2 ∧ i.colA e.1 = i.colC e.2

lemma T0_isTerm : i.IsTerm i.T0 := by
  refine ⟨fun e he => ?_, ?_, ?_, ?_⟩
  · simp only [T0, mem_filter, mem_univ, true_and] at he; exact ⟨he.1, he.2.1⟩
  · intro e he f hf
    simp only [T0, mem_filter, mem_univ, true_and] at he hf
    constructor
    · intro h
      exact i.colC_inj (by rw [← he.2.1, ← hf.2.1, h]) (by rw [← he.2.2, ← hf.2.2, h])
    · intro h
      exact i.colA_inj (by rw [he.2.1, hf.2.1, h]) (by rw [he.2.2, hf.2.2, h])
  · intro x hx
    obtain ⟨y, hy, hc⟩ := col_surj (w := i.wC) (ρ := i.wA x) (c := i.colA x)
      (by rw [← i.cont_eq hx]; exact col_lt_content (w := i.wA) x)
    exact ⟨y, by simp [T0, hx, hy, hc]⟩
  · intro y hy
    obtain ⟨x, hx, hc⟩ := col_surj (w := i.wA) (ρ := i.wC y) (c := i.colC y)
      (by rw [i.cont_eq hy]; exact col_lt_content (w := i.wC) y)
    exact ⟨x, by simp [T0, hx, hc, hy]⟩

lemma rb_of_lt {x : Fin (n + B)} (h : i.colA x < i.lam1) : i.rb x = some ⟨_, h⟩ := by
  unfold rb; simp [h]

lemma cb_of_lt {y : Fin n} (h : i.colC y < i.lam1) : i.cb y = some ⟨_, h⟩ := by
  unfold cb; simp [h]

lemma T0_legal : ∀ e ∈ i.T0, i.blocks.Legal e := by
  intro e he
  simp only [T0, mem_filter, mem_univ, true_and] at he
  have h1 := i.colA_lt he.1
  have h2 : i.colC e.2 < i.lam1 := he.2.2 ▸ h1
  show i.rb e.1 = i.cb e.2
  rw [i.rb_of_lt h1, i.cb_of_lt h2]; simp [he.2.2]

/-- The only term of `P_i` legal for the blocks of `i` is `T0`. -/
lemma eq_T0 {T : Finset (E (n + B) n)} (hT : i.IsTerm T) (hl : ∀ e ∈ T, i.blocks.Legal e) :
    T = i.T0 := by
  have sub : T ⊆ i.T0 := by
    intro e he
    obtain ⟨h1, h2⟩ := hT.1 e he
    have hlt := i.colA_lt h1
    have hle : i.rb e.1 = i.cb e.2 := hl e he
    rw [i.rb_of_lt hlt] at hle
    have := (i.cb_eq_some).mp hle.symm
    simp only [T0, mem_filter, mem_univ, true_and]
    exact ⟨h1, h2, this.symm⟩
  refine Subset.antisymm sub fun e he => ?_
  have he' := he
  simp only [T0, mem_filter, mem_univ, true_and] at he'
  obtain ⟨y, hy⟩ := hT.2.2.1 e.1 he'.1
  have hy0 := sub hy
  simp only [T0, mem_filter, mem_univ, true_and] at hy0
  have : y = e.2 := i.colC_inj (by rw [← hy0.2.1, he'.2.1])
    (by rw [← hy0.2.2, he'.2.2])
  rw [this] at hy; exact hy

lemma sparePart_T0 : i.blocks.sparePart i.T0 = ∅ := by
  ext ⟨a, b⟩
  simp only [Blocks.sparePart, T0, mem_filter, mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro h
  have h1 := i.colA_lt h.1
  have h2 := (i.rb_eq_none).mp (i.blocks.sr.symm a).2
  omega

lemma blockVal_T0 (K : Type*) [Field K] : (i.blocks.blockVal i.T0 : K) = 1 := by
  unfold Blocks.blockVal
  refine prod_eq_one fun c _ => ?_
  rw [DetBlock.g_diag_of_unique]
  · simp
  · rintro ⟨a, b⟩ hab
    simp only [Blocks.blockPart, T0, mem_filter, mem_univ, true_and] at hab
    obtain ⟨-, hw, hc⟩ := hab
    set x := (i.blocks.π c).symm a
    have ha : i.blocks.π c x = a := Equiv.apply_symm_apply _ _
    have hwa : i.wC a.1 = i.wA x.1 := ha ▸ i.blockEquiv_wC c x
    have hca : i.colC a.1 = c := (i.cb_eq_some).mp a.2
    have hcx : i.colA x.1 = c := i.colA_of_rb x
    exact Subtype.ext (i.colC_inj (by rw [hwa, hw]) (by rw [hca, ← hc, hcx]))
  · have key : ∀ a : i.blocks.Col c,
        (∀ e ∈ i.blocks.blockPart c i.T0, e.1 ≠ a) → i.wC a.1 = 0 := by
      intro a ha
      by_contra h0
      set x := (i.blocks.π c).symm a
      have hx : i.blocks.π c x = a := Equiv.apply_symm_apply _ _
      have hwa : i.wC a.1 = i.wA x.1 := hx ▸ i.blockEquiv_wC c x
      have hca : i.colC a.1 = c := (i.cb_eq_some).mp a.2
      have hcx : i.colA x.1 = c := i.colA_of_rb x
      apply ha (a, a) _ rfl
      simp only [Blocks.blockPart, T0, mem_filter, mem_univ, true_and]
      exact ⟨by rw [← hwa]; exact h0, hwa.symm, by rw [hcx, hca]⟩
    intro a b ha hb
    exact Subtype.ext (i.colC_inj (by rw [key a ha, key b hb])
      (by rw [(i.cb_eq_some).mp a.2, (i.cb_eq_some).mp b.2]))

lemma T0_mem : i.T0 ∈ i.terms := by simp [terms, i.T0_isTerm]

/-- **The diagonal of Lemma 4.7**: `D_i(P_i) = 1` whenever the design value has `φ(∅) = 1`. -/
theorem D_P_self {K : Type*} [Field K] (φ : Alg K i.blocks.ms i.blocks.ns →ₗ[K] K)
    (hφ : φ (bas K ∅) = 1) : i.blocks.D φ (i.P K) = 1 := by
  rw [P, map_sum]
  simp only [Blocks.D_bas]
  rw [sum_eq_single i.T0]
  · rw [Blocks.Dval_of_legal φ i.T0_legal, i.sparePart_T0, hφ, mul_one, i.blockVal_T0]
  · intro T hT hne
    exact Blocks.Dval_of_illegal φ fun hl => hne (i.eq_T0 (mem_filter.mp hT).2 hl)
  · intro h; exact absurd i.T0_mem h

/-! ### Off the diagonal: Lemma 4.7 -/

lemma card_col_pos (c : Fin i.lam1) : 1 ≤ Fintype.card (i.blocks.Col c) := by
  obtain ⟨y, hy, hc⟩ := col_surj (w := i.wC) (ρ := 0) (c := c)
    (by rw [i.cont0C]; exact c.2.trans_le i.lam1_le)
  rw [i.card_col]
  exact card_pos.mpr ⟨y, by simp [hc]⟩

lemma card_rows_block (c : Fin i.lam1) :
    Fintype.card (i.blocks.Col c) = (univ.filter fun x : Fin (n + B) => i.colA x = c).card := by
  rw [← Fintype.card_congr (i.blocks.π c), Fintype.card_subtype]
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; exact i.rb_eq_some

/-- **Izgarshev's support relation** (the pattern of paper Lemma 4.7): some term `T` of `P_i`
has every edge inside a block of `k`, exactly `a_c − 1` edges in block `c` (`a_c` = the
length of column `c` of `A_k`), and no two labels of one tail row of `A_i` in one block of `k`.
This is `support` in `checks/ordering_check.py`. -/
def Support (k i : GoodPair n B j) : Prop :=
  ∃ T ∈ i.terms,
    (∀ e ∈ T, k.colA e.1 < k.lam1 ∧ k.colA e.1 = k.colC e.2) ∧
    (∀ c < k.lam1, (T.filter fun e => k.colA e.1 = c).card + 1 =
      (univ.filter fun x : Fin (n + B) => k.colA x = c).card) ∧
    (∀ x x', i.wA x ≠ 0 → x ≠ x' → i.wA x = i.wA x' → k.colA x ≠ k.colA x')

lemma wA_swap {x x' : Fin (n + B)} (h : i.wA x = i.wA x') (v : Fin (n + B)) :
    i.wA (Equiv.swap x x' v) = i.wA v := by
  rw [Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp_all

lemma isTerm_swap {x x' : Fin (n + B)} (h : i.wA x = i.wA x') {T : Finset (E (n + B) n)}
    (hT : i.IsTerm T) : i.IsTerm (T.image (Prod.map (Equiv.swap x x') id)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    intro e he; simpa [i.wA_swap h] using h1 e he
  · simp only [IsMatching, Finset.forall_mem_image]
    intro e he f hf; simpa using h2 e he f hf
  · intro v hv
    obtain ⟨y, hy⟩ := h3 (Equiv.swap x x' v) (by rwa [i.wA_swap h])
    exact ⟨y, mem_image.mpr ⟨_, hy, by simp⟩⟩
  · intro y hy
    obtain ⟨v, hv⟩ := h4 y hy
    exact ⟨_, mem_image.mpr ⟨_, hv, rfl⟩⟩

/-- **Lemma 4.7, vanishing.**  If two labels of one tail row of `A_i` lie in one block of `k`,
then `D_k(P_i) = 0`: swapping them is a sign-reversing involution on the terms of `P_i`. -/
theorem D_P_eq_zero_of_bad (k : GoodPair n B j) {K : Type*} [Field K]
    (φ : Alg K k.blocks.ms k.blocks.ns →ₗ[K] K) {x x' : Fin (n + B)} (hne : x ≠ x')
    (htail : i.wA x ≠ 0) (hrow : i.wA x = i.wA x') (hlt : k.colA x < k.lam1)
    (hcol : k.colA x = k.colA x') : k.blocks.D φ (i.P K) = 0 := by
  have hx : k.blocks.rb x = some ⟨_, hlt⟩ := k.rb_of_lt hlt
  have hx' : k.blocks.rb x' = some ⟨_, hlt⟩ := (k.rb_eq_some).mpr hcol.symm
  rw [P, map_sum]
  simp only [Blocks.D_bas]
  refine sum_involution (fun T _ => T.image (Prod.map (Equiv.swap x x') id)) ?_ ?_ ?_ ?_
  · intro T _
    rw [Blocks.Dval_swap k.blocks φ hne hx hx', add_neg_cancel]
  · intro T hT _ heq
    obtain ⟨y, hy⟩ := (mem_filter.mp hT).2.2.2.1 x htail
    have : (x', y) ∈ T := by
      rw [← heq]; exact mem_image.mpr ⟨_, hy, by simp⟩
    exact hne (((mem_filter.mp hT).2.2.1 _ hy _ this).mpr rfl)
  · intro T hT
    exact mem_filter.mpr ⟨mem_univ _, i.isTerm_swap hrow (mem_filter.mp hT).2⟩
  · intro T _
    rw [image_image]
    convert image_id (s := T)
    ext e <;> simp

/-- **Lemma 4.7, support.**  `D_k(P_i) ≠ 0` (for any design value) implies `Support k i`. -/
theorem support_of_ne (k : GoodPair n B j) {K : Type*} [Field K]
    (φ : Alg K k.blocks.ms k.blocks.ns →ₗ[K] K) (h : k.blocks.D φ (i.P K) ≠ 0) :
    Support k i := by
  have h' := h
  rw [P, map_sum] at h'
  simp only [Blocks.D_bas] at h'
  obtain ⟨T, hT, hne⟩ := exists_ne_zero_of_sum_ne_zero h'
  have hTt := (mem_filter.mp hT).2
  have hl : ∀ e ∈ T, k.blocks.Legal e := by
    by_contra hl; exact hne (Blocks.Dval_of_illegal φ hl)
  have hdeg := Blocks.degree hne
  rw [k.blocks_layer] at hdeg
  have hcard := i.term_card_le hTt
  have hsp : (k.blocks.sparePart T).card = 0 := by omega
  rw [Blocks.card_sparePart hl, card_eq_zero, filter_eq_empty_iff] at hsp
  have hin : ∀ e ∈ T, k.colA e.1 < k.lam1 ∧ k.colA e.1 = k.colC e.2 := by
    intro e he
    have h1 : k.colA e.1 < k.lam1 := by
      by_contra h1; exact hsp he ((k.rb_eq_none).mpr (not_lt.mp h1))
    have h2 : k.rb e.1 = k.cb e.2 := hl e he
    rw [k.rb_of_lt h1] at h2
    exact ⟨h1, ((k.cb_eq_some).mp h2.symm).symm⟩
  refine ⟨T, hT, hin, ?_, ?_⟩
  · -- every block gets exactly `a_c − 1` edges
    have hsplit := Blocks.card_split hl
    have hsp0 : (k.blocks.sparePart T).card = 0 := by
      rw [Blocks.card_sparePart hl, card_eq_zero, filter_eq_empty_iff]; exact hsp
    have hge : ∀ c ∈ (univ : Finset (Fin k.blocks.k)),
        Fintype.card (k.blocks.Col c) - 1 ≤ (k.blocks.blockPart c T).card :=
      fun c _ => by have := Blocks.card_block_of_ne hne c; omega
    have hlay := k.blocks_layer
    unfold Blocks.layer at hlay
    have heq := (sum_eq_sum_iff_of_le hge).mp (by omega)
    intro c hc
    have e1 := heq ⟨c, hc⟩ (mem_univ _)
    have e2 := Blocks.card_blockPart (β := k.blocks) ⟨c, hc⟩ hl
    have e3 := k.card_rows_block ⟨c, hc⟩
    have e4 := k.card_col_pos ⟨c, hc⟩
    have e5 : (T.filter fun e => k.colA e.1 = c) =
        T.filter fun e => k.blocks.rb e.1 = some ⟨c, hc⟩ := by
      ext e; simp only [mem_filter]
      exact and_congr_right fun _ => (k.rb_eq_some (c := ⟨c, hc⟩)).symm
    rw [e5, ← e2, ← e1]
    rw [← e3]; exact Nat.sub_add_cancel e4
  · intro x x' hx hne' hrow hcol
    obtain ⟨y, hy⟩ := hTt.2.2.1 x hx
    exact h (i.D_P_eq_zero_of_bad k φ hne' hx hrow (hin _ hy).1 hcol)

/-! ### Izgarshev's order -/

/-- The shape `λ` (padded with zeros to length `n`). -/
def shape : List ℕ := List.ofFn fun ρ : Fin n => content i.wC (ρ + 1)

/-- Izgarshev's order: shapes in decreasing lexicographic order, then the row word of `A`,
then that of `C`, in increasing lexicographic order (`izgarshev_key` in
`checks/ordering_check.py`). -/
def key : Lex ((List ℕ)ᵒᵈ × Lex (List ℕ × List ℕ)) :=
  toLex (OrderDual.toDual i.shape, toLex (List.ofFn i.wA, List.ofFn i.wC))

lemma key_injective : Function.Injective (key : GoodPair n B j → _) := by
  intro k i h
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨-, hA, hC⟩ := h
  have hA' := List.ofFn_injective hA
  have hC' := List.ofFn_injective hC
  apply Subtype.ext
  refine Prod.ext (funext fun x => Fin.ext (congrFun hA' x)) (funext fun y => Fin.ext (congrFun hC' y))

instance : LinearOrder (GoodPair n B j) := LinearOrder.lift' key key_injective

lemma lt_iff_key {k i : GoodPair n B j} : k < i ↔ key k < key i := Iff.rfl

end GoodPair
end TheoremP.Tableau
