module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Row insertion (Schensted) on tableaux with rows as finite sets

A tableau is a list of rows, each a `Finset ℕ` (its entries in increasing order).  Column
strictness between an upper row `r` and the next row `s` is stated by counting:
`Strict r s : ∀ b, #{z ∈ s | z ≤ b} ≤ #{z ∈ r | z < b}` (the `k`-th entry of `s` exceeds the
`k`-th entry of `r`, and `s` is no longer than `r`).

* `rowIns x r`: insert `x` into a row, bumping the least entry `> x` if there is one.
* `ins T x`: Schensted insertion; returns the new tableau and the row of the new box.
* `ins_tab`: insertion preserves tableaux (`Tab`: column strict, nonempty, disjoint rows).
* `ins_inj`: a tableau and an entry are determined by the result and the row of the new box.

Only what the count `#terminal ≤ h_j` in `CitedStraightening.lean` needs is proved.

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Finset

namespace TheoremP.RSK

/-- Column strictness of an upper row `r` over the next row `s`, by counting. -/
def Strict (r s : Finset ℕ) : Prop :=
  ∀ b, (s.filter (· ≤ b)).card ≤ (r.filter (· < b)).card

/-- A tableau: column strict, nonempty rows, disjoint rows. -/
def Tab (T : List (Finset ℕ)) : Prop :=
  T.IsChain Strict ∧ (∀ r ∈ T, r.Nonempty) ∧ T.Pairwise Disjoint

/-- The entries of a tableau. -/
def ent (T : List (Finset ℕ)) : Finset ℕ := T.foldr (· ∪ ·) ∅

lemma mem_ent {T : List (Finset ℕ)} {x : ℕ} : x ∈ ent T ↔ ∃ r ∈ T, x ∈ r := by
  induction T with
  | nil => simp [ent]
  | cons r T ih =>
    simp only [ent, List.foldr_cons, mem_union] at ih ⊢
    rw [ih]; simp

lemma ent_cons (r : Finset ℕ) (T : List (Finset ℕ)) : ent (r :: T) = r ∪ ent T := rfl

/-- Insert `x` into a row: replace the least entry `> x`, if any (returned as the bump). -/
def rowIns (x : ℕ) (r : Finset ℕ) : Finset ℕ × Option ℕ :=
  if h : (r.filter (x < ·)).Nonempty then
    (insert x (r.erase ((r.filter (x < ·)).min' h)), some ((r.filter (x < ·)).min' h))
  else (insert x r, none)

/-- Schensted insertion: the new tableau and the row index of the new box. -/
def ins : List (Finset ℕ) → ℕ → List (Finset ℕ) × ℕ
  | [], x => ([{x}], 0)
  | r :: T, x =>
    match rowIns x r with
    | (r', none) => (r' :: T, 0)
    | (r', some y) => (r' :: (ins T y).1, (ins T y).2 + 1)

/-! ## Row insertion -/

/-- The bump case of `rowIns`, spelled out. -/
lemma rowIns_some {x : ℕ} {r : Finset ℕ} {y : ℕ} (h : (rowIns x r).2 = some y) :
    y ∈ r ∧ x < y ∧ (∀ z ∈ r, x < z → y ≤ z) ∧ (rowIns x r).1 = insert x (r.erase y) := by
  unfold rowIns at h ⊢
  split_ifs at h ⊢ with hne
  · simp only [Option.some.injEq] at h
    subst h
    have hm := min'_mem _ hne
    rw [mem_filter] at hm
    exact ⟨hm.1, hm.2, fun z hz hxz => min'_le _ _ (mem_filter.mpr ⟨hz, hxz⟩), rfl⟩

lemma rowIns_none {x : ℕ} {r : Finset ℕ} (h : (rowIns x r).2 = none) :
    (∀ z ∈ r, z ≤ x) ∧ (rowIns x r).1 = insert x r := by
  unfold rowIns at h ⊢
  split_ifs at h ⊢ with hne
  refine ⟨fun z hz => ?_, rfl⟩
  by_contra hzx
  exact hne ⟨z, mem_filter.mpr ⟨hz, by omega⟩⟩

/-! ## Counting lemmas -/

lemma card_filter_insert (r : Finset ℕ) {x : ℕ} (hx : x ∉ r) (p : ℕ → Prop) [DecidablePred p] :
    ((insert x r).filter p).card = (r.filter p).card + (if p x then 1 else 0) := by
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hx])]
  · rfl

lemma card_filter_erase' (r : Finset ℕ) {y : ℕ} (hy : y ∈ r) (p : ℕ → Prop) [DecidablePred p] :
    ((r.erase y).filter p).card + (if p y then 1 else 0) = (r.filter p).card := by
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hy, h⟩)]
    have := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, h⟩⟩; omega
  · rw [erase_eq_of_notMem (by simp [h])]; simp

lemma card_filter_insert_erase (r : Finset ℕ) {x y : ℕ} (hx : x ∉ r) (hy : y ∈ r)
    (p : ℕ → Prop) [DecidablePred p] :
    ((insert x (r.erase y)).filter p).card + (if p y then 1 else 0) =
      (r.filter p).card + (if p x then 1 else 0) := by
  have hx' : x ∉ r.erase y := fun h => hx (mem_of_mem_erase h)
  rw [card_filter_insert _ hx' p]
  have := card_filter_erase' r hy p
  omega

lemma Strict.mono {r r' s : Finset ℕ} (h : r ⊆ r') (hs : Strict r s) : Strict r' s :=
  fun b => (hs b).trans (card_le_card (filter_subset_filter _ h))

/-- `Strict` at `b = x − 1`: entries of the lower row below `x` are no more than those of the
upper row below `x`. -/
lemma Strict.lt {r s : Finset ℕ} (h : Strict r s) (x : ℕ) :
    (s.filter (· < x)).card ≤ (r.filter (· < x)).card := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 := h (x - 1)
    have e1 : s.filter (· < x) = s.filter (· ≤ x - 1) := by
      ext z; simp only [mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have h2 : (r.filter (· < x - 1)).card ≤ (r.filter (· < x)).card :=
      card_le_card (fun z hz => by
        simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
    rw [e1]; omega

/-- **Column strictness after a bump**: if `w` bumped `x` from the upper row `q`, and `x`
then went into the lower row `r` (bumping `y`, or at the end), the new rows are strict. -/
lemma strict_after_bump {q r : Finset ℕ} {w x : ℕ} (hqr : Strict q r) (hwq : w ∉ q)
    (hxq : x ∈ q) (hwx : w < x) (hmin : ∀ z ∈ q, w < z → x ≤ z) (hxr : x ∉ r) :
    Strict (insert w (q.erase x)) (rowIns x r).1 := by
  set q' := insert w (q.erase x)
  have hq' : ∀ b, (q'.filter (· < b)).card + (if x < b then 1 else 0) =
      (q.filter (· < b)).card + (if w < b then 1 else 0) :=
    fun b => card_filter_insert_erase q hwq hxq _
  have hqx : (q.filter (· < x)).card + 1 ≤ (q.filter (· ≤ x)).card := by
    have : q.filter (· ≤ x) = insert x (q.filter (· < x)) := by
      ext z; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hz, hzx⟩; rcases Nat.lt_or_eq_of_le hzx with h | h
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hz, hzx⟩); exact ⟨hxq, le_rfl⟩; exact ⟨hz, hzx.le⟩
    rw [this, card_insert_of_notMem (by simp)]
  have hqmono : ∀ b, x < b → (q.filter (· ≤ x)).card ≤ (q.filter (· < b)).card :=
    fun b hb => card_le_card (fun z hz => by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
  have hrlt := hqr.lt x
  cases hb : (rowIns x r).2 with
  | some y =>
    obtain ⟨hyr, hxy, hymin, hrow⟩ := rowIns_some hb
    rw [hrow]
    intro b
    have hr' := card_filter_insert_erase r hxr hyr (· ≤ b)
    have := hq' b; have := hqr b
    by_cases h1 : b < x
    · simp only [show ¬ (y ≤ b) by omega, show ¬ (x ≤ b) by omega, show ¬ (x < b) by omega,
        if_false] at *
      split_ifs at * <;> omega
    · by_cases h2 : b < y
      · have hrb : r.filter (· ≤ b) = r.filter (· < x) := by
          ext z; simp only [mem_filter]; constructor
          · rintro ⟨hz, hzb⟩
            refine ⟨hz, ?_⟩
            by_contra hzx
            have hne : z ≠ x := fun h => hxr (h ▸ hz)
            have := hymin z hz (by omega); omega
          · rintro ⟨hz, hzx⟩; exact ⟨hz, by omega⟩
        rw [hrb] at hr'
        simp only [show ¬ (y ≤ b) by omega, show x ≤ b by omega, show w < b by omega,
          if_true, if_false] at *
        by_cases h3 : x < b
        · have := hqmono b h3; simp only [h3, if_true] at *; omega
        · have hxb : x = b := by omega
          subst hxb; simp only [lt_irrefl, if_false] at *; omega
      · simp only [show y ≤ b by omega, show x ≤ b by omega, show x < b by omega,
          show w < b by omega, if_true] at *
        omega
  | none =>
    obtain ⟨hall, hrow⟩ := rowIns_none hb
    rw [hrow]
    intro b
    have hr' := card_filter_insert r hxr (· ≤ b)
    have := hq' b; have := hqr b
    have hall' : ∀ z ∈ r, z < x := fun z hz => lt_of_le_of_ne (hall z hz) (fun h => hxr (h ▸ hz))
    by_cases h1 : b < x
    · simp only [show ¬ (x ≤ b) by omega, show ¬ (x < b) by omega, if_false] at *
      split_ifs at * <;> omega
    · have hrb : r.filter (· ≤ b) = r.filter (· < x) := by
        ext z; simp only [mem_filter]; constructor
        · rintro ⟨hz, _⟩; exact ⟨hz, hall' z hz⟩
        · rintro ⟨hz, hzx⟩; exact ⟨hz, by omega⟩
      rw [hrb] at hr'
      simp only [show x ≤ b by omega, show w < b by omega, if_true] at *
      by_cases h3 : x < b
      · have := hqmono b h3; simp only [h3, if_true] at *; omega
      · have hxb : x = b := by omega
        subst hxb; simp only [lt_irrefl, if_false] at *; omega

/-- A new row `{x}` under a row from which `x` was bumped by `w`. -/
lemma strict_new_row {q : Finset ℕ} {w x : ℕ} (hwx : w < x) :
    Strict (insert w (q.erase x)) {x} := by
  intro b
  by_cases hb : x ≤ b
  · have : ({x} : Finset ℕ).filter (· ≤ b) = {x} := by ext z; simp; omega
    rw [this, card_singleton]
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_insert_self _ _, by omega⟩⟩
  · have : ({x} : Finset ℕ).filter (· ≤ b) = ∅ := by ext z; simp; omega
    rw [this]; simp

/-! ## Insertion preserves tableaux -/

lemma ins_none {r : Finset ℕ} {T : List (Finset ℕ)} {x : ℕ} {r' : Finset ℕ}
    (h : rowIns x r = (r', none)) : ins (r :: T) x = (r' :: T, 0) := by
  simp [ins, h]

lemma ins_some {r : Finset ℕ} {T : List (Finset ℕ)} {x : ℕ} {r' : Finset ℕ} {y : ℕ}
    (h : rowIns x r = (r', some y)) : ins (r :: T) x = (r' :: (ins T y).1, (ins T y).2 + 1) := by
  simp [ins, h]

lemma rowIns_none' {x : ℕ} {r r' : Finset ℕ} (h : rowIns x r = (r', none)) :
    (∀ z ∈ r, z ≤ x) ∧ r' = insert x r := by
  have hb : (rowIns x r).2 = none := by rw [h]
  have := rowIns_none hb; rw [h] at this; exact this

lemma rowIns_some' {x : ℕ} {r r' : Finset ℕ} {y : ℕ} (h : rowIns x r = (r', some y)) :
    y ∈ r ∧ x < y ∧ (∀ z ∈ r, x < z → y ≤ z) ∧ r' = insert x (r.erase y) := by
  have hb : (rowIns x r).2 = some y := by rw [h]
  have := rowIns_some hb; rw [h] at this; exact this

lemma ent_ins : ∀ (T : List (Finset ℕ)) (x : ℕ), ent (ins T x).1 = insert x (ent T)
  | [], x => by simp [ins, ent]
  | r :: T, x => by
    rcases hrow : rowIns x r with ⟨r', _ | y⟩
    · rw [ins_none hrow, (rowIns_none' hrow).2]
      simp only [ent_cons]; rw [insert_union]
    · obtain ⟨hyr, hxy, _, hr'⟩ := rowIns_some' hrow
      rw [ins_some hrow, hr']
      simp only [ent_cons, ent_ins T y]
      ext z; simp only [mem_union, mem_insert, mem_erase]
      constructor
      · rintro ((h | ⟨_, h⟩) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (h ▸ hyr))
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hzy : z = y
          · exact Or.inr (Or.inl hzy)
          · exact Or.inl (Or.inr ⟨hzy, h⟩)
        · exact Or.inr (Or.inr h)

lemma Tab.tail {r : Finset ℕ} {T : List (Finset ℕ)} (h : Tab (r :: T)) : Tab T :=
  ⟨h.1.tail, fun s hs => h.2.1 s (by simp [hs]), (List.pairwise_cons.mp h.2.2).2⟩

/-- **Insertion preserves tableaux**, together with column strictness against a row above
from which `x` was bumped. -/
theorem ins_tab : ∀ (T : List (Finset ℕ)) (x : ℕ), Tab T → x ∉ ent T →
    Tab (ins T x).1 ∧
      ∀ q w, (∀ h : T ≠ [], Strict q (T.head h)) → w ∉ q → x ∈ q → w < x →
        (∀ z ∈ q, w < z → x ≤ z) → ∃ h : (ins T x).1 ≠ [],
          Strict (insert w (q.erase x)) ((ins T x).1.head h)
  | [], x, _, _ => by
    refine ⟨⟨List.isChain_singleton _, by simp [ins], by simp [ins]⟩, fun q w _ _ _ hwx _ => ?_⟩
    exact ⟨by simp [ins], strict_new_row hwx⟩
  | r :: T, x, hT, hx => by
    have hxr : x ∉ r := fun h => hx (mem_ent.mpr ⟨r, by simp, h⟩)
    have hxT : x ∉ ent T := fun h => hx (by rw [ent_cons]; exact mem_union_right _ h)
    have hTtab : Tab T := hT.tail
    have hdr : ∀ s ∈ T, Disjoint r s := (List.pairwise_cons.mp hT.2.2).1
    have hrT : ∀ h : T ≠ [], Strict r (T.head h) := by
      intro h
      cases T with
      | nil => exact absurd rfl h
      | cons s T' => exact (List.isChain_cons_cons.mp hT.1).1
    rcases hrow : rowIns x r with ⟨r', _ | y⟩
    · obtain ⟨_, hr'⟩ := rowIns_none' hrow
      rw [ins_none hrow]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · cases T with
        | nil => exact List.isChain_singleton _
        | cons s T' =>
          exact List.isChain_cons_cons.mpr
            ⟨hr' ▸ (List.isChain_cons_cons.mp hT.1).1.mono (subset_insert _ _),
              (List.isChain_cons_cons.mp hT.1).2⟩
      · intro s hs
        rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [hr']; exact insert_nonempty _ _
        · exact hT.2.1 s (by simp [hs])
      · refine List.Pairwise.cons ?_ (List.pairwise_cons.mp hT.2.2).2
        intro s hs
        rw [hr', disjoint_insert_left]
        exact ⟨fun h => hxT (mem_ent.mpr ⟨s, hs, h⟩), hdr s hs⟩
      · intro q w hq hwq hxq hwx hmin
        refine ⟨by simp, ?_⟩
        have := strict_after_bump (q := q) (r := r) (w := w) (x := x)
          (hq (by simp)) hwq hxq hwx hmin hxr
        rw [hrow] at this; exact this
    · obtain ⟨hyr, hxy, hymin, hr'⟩ := rowIns_some' hrow
      have hyT : y ∉ ent T := by
        intro h; obtain ⟨s, hs, hys⟩ := mem_ent.mp h
        exact disjoint_left.mp (hdr s hs) hyr hys
      obtain ⟨htab, hhead⟩ := ins_tab T y hTtab hyT
      obtain ⟨hne', hstrict⟩ := hhead r x hrT hxr hyr hxy hymin
      rw [ins_some hrow]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · have hch' := htab.1
        revert hne' hstrict hch'
        cases (ins T y).1 with
        | nil => intro h; exact absurd rfl h
        | cons s T' =>
          intro _ hs hch'
          exact List.isChain_cons_cons.mpr ⟨hr' ▸ hs, hch'⟩
      · intro s hs
        rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [hr']; exact insert_nonempty _ _
        · exact htab.2.1 s hs
      · refine List.Pairwise.cons ?_ htab.2.2
        intro s hs
        have hsub : s ⊆ ent (ins T y).1 := fun z hz => mem_ent.mpr ⟨s, hs, hz⟩
        rw [ent_ins] at hsub
        rw [disjoint_left, hr']
        intro z hz hzs
        have := hsub hzs
        rw [mem_insert] at this hz
        rcases hz with rfl | hz
        · rcases this with h | h
          · omega
          · exact hxT h
        · rw [mem_erase] at hz
          rcases this with h | h
          · exact hz.1 h
          · obtain ⟨s', hs', hzs'⟩ := mem_ent.mp h
            exact disjoint_left.mp (hdr s' hs') hz.2 hzs'
      · intro q w hq hwq hxq hwx hmin
        refine ⟨by simp, ?_⟩
        have := strict_after_bump (q := q) (r := r) (w := w) (x := x)
          (hq (by simp)) hwq hxq hwx hmin hxr
        rw [hrow] at this; exact this

/-! ## Injectivity -/

lemma rowIns_inj {x x' : ℕ} {r r' : Finset ℕ} (hx : x ∉ r) (hx' : x' ∉ r')
    (h : rowIns x r = rowIns x' r') : x = x' ∧ r = r' := by
  rcases hrow : rowIns x r with ⟨s, _ | y⟩
  · have hrow' : rowIns x' r' = (s, none) := by rw [← h, hrow]
    obtain ⟨hall, hs⟩ := rowIns_none' hrow
    obtain ⟨hall', hs'⟩ := rowIns_none' hrow'
    have he : insert x r = insert x' r' := by rw [← hs, ← hs']
    have hxx : x = x' := by
      have h1 : x' ∈ insert x r := he ▸ mem_insert_self _ _
      have h2 : x ∈ insert x' r' := he ▸ mem_insert_self _ _
      rw [mem_insert] at h1 h2
      rcases h1 with h1 | h1
      · exact h1.symm
      · rcases h2 with h2 | h2
        · exact h2
        · have := hall x' h1; have := hall' x h2; omega
    subst hxx
    refine ⟨rfl, ?_⟩
    rw [← erase_insert hx, he, erase_insert hx']
  · have hrow' : rowIns x' r' = (s, some y) := by rw [← h, hrow]
    obtain ⟨hyr, hxy, hymin, hs⟩ := rowIns_some' hrow
    obtain ⟨hyr', hxy', hymin', hs'⟩ := rowIns_some' hrow'
    have he : insert x (r.erase y) = insert x' (r'.erase y) := by rw [← hs, ← hs']
    have key : ∀ {x : ℕ} {r : Finset ℕ}, x ∉ r → y ∈ r → x < y → (∀ z ∈ r, x < z → y ≤ z) →
        ∀ z ∈ insert x (r.erase y), z < y → z ≤ x := by
      intro x r hx hyr hxy hymin z hz hzy
      rw [mem_insert, mem_erase] at hz
      rcases hz with rfl | ⟨hzy', hz⟩
      · exact le_rfl
      · by_contra hzx; push Not at hzx
        have := hymin z hz hzx; omega
    have hxx : x = x' := by
      have h1 : x' ∈ insert x (r.erase y) := he ▸ mem_insert_self _ _
      have h2 : x ∈ insert x' (r'.erase y) := he ▸ mem_insert_self _ _
      have := key hx hyr hxy hymin x' h1 hxy'
      have := key hx' hyr' hxy' hymin' x h2 hxy
      omega
    subst hxx
    refine ⟨rfl, ?_⟩
    have hxe : x ∉ r.erase y := fun h => hx (mem_of_mem_erase h)
    have hxe' : x ∉ r'.erase y := fun h => hx' (mem_of_mem_erase h)
    have : r.erase y = r'.erase y := by rw [← erase_insert hxe, he, erase_insert hxe']
    rw [← insert_erase hyr, this, insert_erase hyr']

lemma ins_fst_cons_ne {r : Finset ℕ} {T : List (Finset ℕ)} {x : ℕ} (hT : Tab (r :: T))
    (hx : x ∉ ent (r :: T)) {x' : ℕ} : (ins (r :: T) x).1 ≠ [{x'}] ∨ (ins (r :: T) x).2 ≠ 0 := by
  have hxr : x ∉ r := fun h => hx (mem_ent.mpr ⟨r, by simp, h⟩)
  rcases hrow : rowIns x r with ⟨s, _ | y⟩
  · left
    rw [ins_none hrow]
    obtain ⟨_, hs⟩ := rowIns_none' hrow
    intro h
    simp only [List.cons.injEq] at h
    obtain ⟨h1, _⟩ := h
    obtain ⟨z, hz⟩ := hT.2.1 r (by simp)
    have hz' : z ∈ ({x'} : Finset ℕ) := h1 ▸ hs ▸ mem_insert_of_mem hz
    have hx'' : x ∈ ({x'} : Finset ℕ) := h1 ▸ hs ▸ mem_insert_self _ _
    rw [mem_singleton] at hz' hx''
    exact hxr (by rw [hx'', ← hz']; exact hz)
  · right; rw [ins_some hrow]; simp

/-- **Injectivity of insertion**: the tableau and the inserted entry are determined by the
result together with the row of the new box. -/
theorem ins_inj : ∀ (T T' : List (Finset ℕ)) (x x' : ℕ), Tab T → Tab T' → x ∉ ent T →
    x' ∉ ent T' → ins T x = ins T' x' → T = T' ∧ x = x'
  | [], [], x, x', _, _, _, _, h => by
    simp only [ins, Prod.mk.injEq, List.cons.injEq, singleton_inj, and_true] at h
    exact ⟨rfl, h⟩
  | [], r' :: T', x, x', _, hT', _, hx', h => by
    exfalso
    rcases ins_fst_cons_ne hT' hx' (x' := x) with h1 | h1
    · exact h1 (by rw [← h]; rfl)
    · exact h1 (by rw [← h]; rfl)
  | r :: T, [], x, x', hT, _, hx, _, h => by
    exfalso
    rcases ins_fst_cons_ne hT hx (x' := x') with h1 | h1
    · exact h1 (by rw [h]; rfl)
    · exact h1 (by rw [h]; rfl)
  | r :: T, r' :: T', x, x', hT, hT', hx, hx', h => by
    have hxr : x ∉ r := fun h => hx (mem_ent.mpr ⟨r, by simp, h⟩)
    have hxr' : x' ∉ r' := fun h => hx' (mem_ent.mpr ⟨r', by simp, h⟩)
    rcases hrow : rowIns x r with ⟨s, _ | y⟩ <;> rcases hrow' : rowIns x' r' with ⟨s', _ | y'⟩
    · rw [ins_none hrow, ins_none hrow'] at h
      simp only [Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨⟨h1, h2⟩, _⟩ := h
      subst h1
      obtain ⟨hxx, hrr⟩ := rowIns_inj hxr hxr' (by rw [hrow, hrow'])
      exact ⟨by rw [hrr, h2], hxx⟩
    · rw [ins_none hrow, ins_some hrow'] at h; simp at h
    · rw [ins_some hrow, ins_none hrow'] at h; simp at h
    · rw [ins_some hrow, ins_some hrow'] at h
      simp only [Prod.mk.injEq, List.cons.injEq, add_left_inj] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨hyr, _, _, _⟩ := rowIns_some' hrow
      obtain ⟨hyr', _, _, _⟩ := rowIns_some' hrow'
      have hyT : y ∉ ent T := by
        intro h; obtain ⟨s, hs, hys⟩ := mem_ent.mp h
        exact disjoint_left.mp ((List.pairwise_cons.mp hT.2.2).1 s hs) hyr hys
      have hyT' : y' ∉ ent T' := by
        intro h; obtain ⟨s, hs, hys⟩ := mem_ent.mp h
        exact disjoint_left.mp ((List.pairwise_cons.mp hT'.2.2).1 s hs) hyr' hys
      obtain ⟨hTT, hyy⟩ := ins_inj T T' y y' hT.tail hT'.tail hyT hyT' (Prod.ext h2 h3)
      subst hyy h1
      obtain ⟨hxx, hrr⟩ := rowIns_inj hxr hxr' (by rw [hrow, hrow'])
      exact ⟨by rw [hrr, hTT], hxx⟩

/-! ## Shapes, the first row, and row indices -/

/-- The length of row `i` (`0` past the last row). -/
def len (T : List (Finset ℕ)) (i : ℕ) : ℕ := (T.getD i ∅).card

lemma len_ins : ∀ (T : List (Finset ℕ)) (x : ℕ), Tab T → x ∉ ent T → ∀ i,
    len (ins T x).1 i = len T i + (if i = (ins T x).2 then 1 else 0)
  | [], x, _, _, i => by
    cases i <;> simp [ins, len]
  | r :: T, x, hT, hx, i => by
    have hxr : x ∉ r := fun h => hx (mem_ent.mpr ⟨r, by simp, h⟩)
    rcases hrow : rowIns x r with ⟨s, _ | y⟩
    · obtain ⟨_, hs⟩ := rowIns_none' hrow
      rw [ins_none hrow]
      cases i with
      | zero => simp [len, hs, card_insert_of_notMem hxr]
      | succ i => simp [len]
    · obtain ⟨hyr, hxy, _, hs⟩ := rowIns_some' hrow
      have hyT : y ∉ ent T := by
        intro h; obtain ⟨t, ht, hyt⟩ := mem_ent.mp h
        exact disjoint_left.mp ((List.pairwise_cons.mp hT.2.2).1 t ht) hyr hyt
      rw [ins_some hrow]
      cases i with
      | zero =>
        simp only [len, List.getD_cons_zero, hs]
        rw [card_insert_of_notMem (fun h => hxr (mem_of_mem_erase h)), card_erase_of_mem hyr]
        have := card_pos.mpr ⟨y, hyr⟩
        simp; omega
      | succ i =>
        have := len_ins T y hT.tail hyT i
        simp only [len, List.getD_cons_succ] at this ⊢
        rw [this]; simp

lemma row0_ins (T : List (Finset ℕ)) (x : ℕ) :
    (ins T x).1.getD 0 ∅ = (rowIns x (T.getD 0 ∅)).1 := by
  cases T with
  | nil =>
    simp only [ins, List.getD_cons_zero, List.getD_nil]
    unfold rowIns; simp
  | cons r T =>
    rcases hrow : rowIns x r with ⟨s, _ | y⟩
    · rw [ins_none hrow]; simp [hrow]
    · rw [ins_some hrow]; simp [hrow]

lemma ins_snd_le : ∀ (T : List (Finset ℕ)) (x : ℕ), (ins T x).2 ≤ T.length
  | [], x => by simp [ins]
  | r :: T, x => by
    rcases hrow : rowIns x r with ⟨s, _ | y⟩
    · rw [ins_none hrow]; simp
    · rw [ins_some hrow]; have := ins_snd_le T y; simp; omega

lemma length_le_card_ent : ∀ (T : List (Finset ℕ)), Tab T → T.length ≤ (ent T).card
  | [], _ => by simp
  | r :: T, hT => by
    have ih := length_le_card_ent T hT.tail
    rw [ent_cons, card_union_of_disjoint]
    · have := card_pos.mpr (hT.2.1 r (by simp)); simp; omega
    · rw [disjoint_left]
      intro z hzr hzT
      obtain ⟨t, ht, hzt⟩ := mem_ent.mp hzT
      exact disjoint_left.mp ((List.pairwise_cons.mp hT.2.2).1 t ht) hzr hzt

lemma strict_getD : ∀ (T : List (Finset ℕ)), Tab T → ∀ i,
    Strict (T.getD i ∅) (T.getD (i + 1) ∅)
  | [], _, i => by intro b; simp
  | [r], _, i => by
    intro b
    cases i <;> simp
  | r :: s :: T, hT, i => by
    cases i with
    | zero => simpa using (List.isChain_cons_cons.mp hT.1).1
    | succ i =>
      have := strict_getD (s :: T) hT.tail i
      simpa using this

lemma strict_card_le {r s : Finset ℕ} (h : Strict r s) : s.card ≤ r.card := by
  have h1 := h ((s ∪ r).sup id + 1)
  have e1 : s.filter (· ≤ (s ∪ r).sup id + 1) = s := by
    ext z; simp only [mem_filter, and_iff_left_iff_imp]; intro hz
    have := le_sup (f := id) (mem_union_left r hz); simp at this; omega
  rw [e1] at h1
  exact h1.trans (card_filter_le _ _)

/-- The (1-based) row of an entry, `0` if absent. -/
def rowIdx : List (Finset ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: T, z => if z ∈ r then 1 else if rowIdx T z = 0 then 0 else rowIdx T z + 1

lemma rowIdx_eq_zero : ∀ (T : List (Finset ℕ)) (z : ℕ), rowIdx T z = 0 ↔ z ∉ ent T
  | [], z => by simp [rowIdx, ent]
  | r :: T, z => by
    have ih := rowIdx_eq_zero T z
    simp only [rowIdx, ent_cons, mem_union, not_or]
    split_ifs with h1 h2 <;> simp_all

lemma rowIdx_eq_succ : ∀ (T : List (Finset ℕ)), Tab T → ∀ (z i : ℕ),
    rowIdx T z = i + 1 ↔ z ∈ T.getD i ∅
  | [], _, z, i => by simp [rowIdx]
  | r :: T, hT, z, i => by
    have ih := rowIdx_eq_succ T hT.tail z
    have hdis : ∀ t ∈ T, Disjoint r t := (List.pairwise_cons.mp hT.2.2).1
    cases i with
    | zero =>
      simp only [rowIdx, List.getD_cons_zero]
      split_ifs with h1 h2 <;> simp_all
    | succ i =>
      simp only [rowIdx, List.getD_cons_succ]
      split_ifs with h1 h2
      · simp only [Nat.reduceEqDiff, false_iff]
        intro hz
        have hT' : T.getD i ∅ ∈ T := by
          by_cases hl : i < T.length
          · rw [List.getD_eq_getElem T ∅ hl]; exact List.getElem_mem hl
          · rw [List.getD_eq_default T ∅ (by omega)] at hz; simp at hz
        exact disjoint_left.mp (hdis _ hT') h1 hz
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
        intro hz
        have := (ih i).mpr hz; omega
      · rw [← ih i]; omega

lemma rowIdx_le : ∀ (T : List (Finset ℕ)) (z : ℕ), rowIdx T z ≤ T.length
  | [], z => by simp [rowIdx]
  | r :: T, z => by
    have := rowIdx_le T z
    simp only [rowIdx, List.length_cons]; split_ifs <;> omega

/-- A tableau is determined by the rows of its entries. -/
lemma eq_of_rowIdx {T T' : List (Finset ℕ)} (hT : Tab T) (hT' : Tab T')
    (h : ∀ z, rowIdx T z = rowIdx T' z) : T = T' := by
  have hrow : ∀ i, T.getD i ∅ = T'.getD i ∅ := by
    intro i; ext z
    rw [← rowIdx_eq_succ T hT, ← rowIdx_eq_succ T' hT', h]
  have hlen : ∀ {T T' : List (Finset ℕ)}, Tab T' → (∀ i, T.getD i ∅ = T'.getD i ∅) →
      T'.length ≤ T.length := by
    intro T T' hT' hr
    by_contra hl; push Not at hl
    obtain ⟨z, hz⟩ := hT'.2.1 (T'[T.length]) (List.getElem_mem hl)
    have := hr T.length
    rw [List.getD_eq_default T ∅ le_rfl, List.getD_eq_getElem T' ∅ hl] at this
    rw [← this] at hz; simp at hz
  have h1 := hlen hT' hrow
  have h2 := hlen hT (fun i => (hrow i).symm)
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have := hrow i
  rwa [List.getD_eq_getElem T ∅ hi, List.getD_eq_getElem T' ∅ hi'] at this

/-! ## Inserting a partial word -/

section Word
variable (f : ℕ → Option ℕ)

/-- The tableau after inserting `f 0, f 1, …, f (k-1)` (skipping `none`). -/
def st : ℕ → List (Finset ℕ)
  | 0 => []
  | k + 1 => match f k with
    | none => st k
    | some c => (ins (st k) c).1

/-- The recording letter of step `k`: `0` if skipped, else `1 +` the row of the new box. -/
def rec (k : ℕ) : ℕ :=
  match f k with
  | none => 0
  | some c => (ins (st f k) c).2 + 1

/-- Distinct letters. -/
def WInj : Prop := ∀ i i' c, f i = some c → f i' = some c → i = i'

variable {f}

lemma st_none {k : ℕ} (h : f k = none) : st f (k + 1) = st f k := by simp [st, h]
lemma st_some {k c : ℕ} (h : f k = some c) : st f (k + 1) = (ins (st f k) c).1 := by
  simp [st, h]
lemma rec_none {k : ℕ} (h : f k = none) : rec f k = 0 := by simp [rec, h]
lemma rec_some {k c : ℕ} (h : f k = some c) : rec f k = (ins (st f k) c).2 + 1 := by
  simp [rec, h]

lemma mem_ent_st : ∀ (k c : ℕ), c ∈ ent (st f k) ↔ ∃ i < k, f i = some c
  | 0, c => by simp [st, ent]
  | k + 1, c => by
    have ih : c ∈ ent (st f k) ↔ ∃ i < k, f i = some c := mem_ent_st k c
    rcases hk : f k with _ | d
    · rw [st_none hk, ih]
      constructor
      · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        refine ⟨i, ?_, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hi
        · subst hi; rw [hk] at h; simp at h
    · rw [st_some hk, ent_ins, mem_insert, ih]
      constructor
      · rintro (rfl | ⟨i, hi, h⟩)
        · exact ⟨k, by omega, hk⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact Or.inr ⟨i, hi, h⟩
        · subst hi; rw [hk] at h; simp at h; exact Or.inl h.symm

lemma not_mem_ent_st (hf : WInj f) {k c : ℕ} (h : f k = some c) : c ∉ ent (st f k) := by
  rw [mem_ent_st]
  rintro ⟨i, hi, h'⟩
  have := hf i k c h' h; omega

lemma tab_nil : Tab [] := ⟨List.isChain_nil, by simp, List.Pairwise.nil⟩

lemma tab_st (hf : WInj f) : ∀ k, Tab (st f k)
  | 0 => tab_nil
  | k + 1 => by
    rcases hk : f k with _ | c
    · rw [st_none hk]; exact tab_st hf k
    · rw [st_some hk]; exact (ins_tab _ _ (tab_st hf k) (not_mem_ent_st hf hk)).1

lemma rec_eq_zero {k : ℕ} : rec f k = 0 ↔ f k = none := by
  rcases hk : f k with _ | c
  · simp [rec_none hk]
  · simp [rec_some hk]

/-- Row lengths count recording letters. -/
lemma len_st (hf : WInj f) : ∀ k ρ, len (st f k) ρ = ((range k).filter fun i => rec f i = ρ + 1).card
  | 0, ρ => by simp [st, len]
  | k + 1, ρ => by
    rw [range_add_one, filter_insert]
    have hnm : k ∉ (range k).filter fun i => rec f i = ρ + 1 := by simp
    rcases hk : f k with _ | c
    · rw [st_none hk, rec_none hk, if_neg (by omega)]; exact len_st hf k ρ
    · rw [st_some hk, rec_some hk, len_ins _ _ (tab_st hf k) (not_mem_ent_st hf hk),
        len_st hf k ρ]
      split_ifs with h1 h2 h2
      · rw [card_insert_of_notMem hnm]
      · omega
      · omega
      · rfl

lemma lt_length_of_len {T : List (Finset ℕ)} {i : ℕ} (h : 0 < len T i) : i < T.length := by
  by_contra hl
  rw [len, List.getD_eq_default T ∅ (by omega)] at h; simp at h

lemma ins_snd_lt (T : List (Finset ℕ)) (x : ℕ) (hT : Tab T) (hx : x ∉ ent T) :
    (ins T x).2 < (ins T x).1.length := by
  apply lt_length_of_len
  rw [len_ins T x hT hx]; simp

/-- Entries of the first row are tops of chains of at least their rank. -/
lemma row0_chain (hf : WInj f) : ∀ k, ∀ y ∈ (st f k).getD 0 ∅,
    ∃ as : List (ℕ × ℕ), as.Pairwise (fun x z => x.1 < z.1 ∧ x.2 < z.2) ∧
      (∀ x ∈ as, f x.1 = some x.2 ∧ x.1 < k ∧ x.2 ≤ y) ∧
      (((st f k).getD 0 ∅).filter (· ≤ y)).card ≤ as.length
  | 0, y, hy => by simp [st] at hy
  | k + 1, y, hy => by
    have ih := row0_chain hf k
    -- lift an old chain to step `k+1`
    have lift : ∀ n', ∀ y' ∈ (st f k).getD 0 ∅, y' ≤ y → (((st f k).getD 0 ∅).filter (· ≤ y')).card ≥
        n' → ∃ as : List (ℕ × ℕ), as.Pairwise (fun x z => x.1 < z.1 ∧ x.2 < z.2) ∧
        (∀ x ∈ as, f x.1 = some x.2 ∧ x.1 < k + 1 ∧ x.2 ≤ y) ∧ n' ≤ as.length := by
      intro n' y' hy' hyy hn
      obtain ⟨as, h1, h2, h3⟩ := ih y' hy'
      exact ⟨as, h1, fun x hx => ⟨(h2 x hx).1, by have := (h2 x hx).2.1; omega,
        (h2 x hx).2.2.trans hyy⟩, by omega⟩
    rcases hk : f k with _ | c
    · rw [st_none hk] at hy ⊢
      exact lift _ y hy le_rfl le_rfl
    · have hc := not_mem_ent_st hf hk
      set r := (st f k).getD 0 ∅ with hr
      have hcr : c ∉ r := by
        intro h; apply hc; rw [mem_ent]
        by_cases hl : 0 < (st f k).length
        · refine ⟨_, ?_, h⟩; rw [hr, List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
        · rw [hr, List.getD_eq_default _ _ (by omega)] at h; simp at h
      rw [st_some hk, row0_ins, ← hr] at hy ⊢
      have hsub : (rowIns c r).1 ⊆ insert c r := by
        rcases hrow : rowIns c r with ⟨s, _ | z⟩
        · rw [(rowIns_none' hrow).2]
        · rw [(rowIns_some' hrow).2.2.2]; exact insert_subset_insert _ (erase_subset _ _)
      rcases lt_trichotomy y c with hyc | rfl | hyc
      · -- below the new entry: nothing changes
        have hyr : y ∈ r := by
          rcases mem_insert.mp (hsub hy) with h | h
          · omega
          · exact h
        refine lift _ y hyr le_rfl ?_
        refine (card_le_card fun z hz => ?_)
        rw [mem_filter] at hz ⊢
        rcases mem_insert.mp (hsub hz.1) with h | h
        · omega
        · exact ⟨h, hz.2⟩
      · -- the new entry: extend the chain ending below it
        have hcount : (((rowIns y r).1).filter (· ≤ y)).card ≤ (r.filter (· < y)).card + 1 := by
          calc _ ≤ ((insert y r).filter (· ≤ y)).card := card_le_card (filter_subset_filter _ hsub)
            _ = (insert y (r.filter (· < y))).card := by
                congr 1; ext z; simp only [mem_filter, mem_insert]
                constructor
                · rintro ⟨rfl | h, h'⟩
                  · exact Or.inl rfl
                  · right; refine ⟨h, lt_of_le_of_ne h' ?_⟩; rintro rfl; exact hcr h
                · rintro (rfl | ⟨h, h'⟩)
                  · exact ⟨Or.inl rfl, le_rfl⟩
                  · exact ⟨Or.inr h, h'.le⟩
            _ ≤ _ := card_insert_le _ _
        by_cases hne : (r.filter (· < y)).Nonempty
        · set x := (r.filter (· < y)).max' hne
          have hx := mem_filter.mp (max'_mem _ hne)
          obtain ⟨as, h1, h2, h3⟩ := ih x hx.1
          have hxx : r.filter (· ≤ x) = r.filter (· < y) := by
            ext z; simp only [mem_filter]
            constructor
            · rintro ⟨h, h'⟩; exact ⟨h, lt_of_le_of_lt h' hx.2⟩
            · rintro ⟨h, h'⟩; exact ⟨h, le_max' _ _ (mem_filter.mpr ⟨h, h'⟩)⟩
          refine ⟨as ++ [(k, y)], ?_, ?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            exact ⟨(h2 a ha).2.1, lt_of_le_of_lt (h2 a ha).2.2 hx.2⟩
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact ⟨(h2 a ha).1, by have := (h2 a ha).2.1; omega,
                (h2 a ha).2.2.trans hx.2.le⟩
            · simp only [List.mem_singleton] at ha; subst ha; exact ⟨hk, by omega, le_rfl⟩
          · rw [hxx] at h3; simp; omega
        · refine ⟨[(k, y)], by simp, ?_, ?_⟩
          · intro a ha; simp only [List.mem_singleton] at ha; subst ha
            exact ⟨hk, by omega, le_rfl⟩
          · rw [not_nonempty_iff_eq_empty.mp hne] at hcount; simpa using hcount
      · -- above the new entry: the bumped entry compensates
        have hyr : y ∈ r := by
          rcases mem_insert.mp (hsub hy) with h | h
          · omega
          · exact h
        rcases hrow : rowIns c r with ⟨s, _ | z⟩
        · have := (rowIns_none' hrow).1 y hyr; omega
        · obtain ⟨hzr, hcz, hmin, hs⟩ := rowIns_some' hrow
          have hzy := hmin y hyr hyc
          refine lift _ y hyr le_rfl ?_
          simp only [hs]
          calc _ ≤ (insert c ((r.erase z).filter (· ≤ y))).card := by
                apply card_le_card; intro w hw
                simp only [mem_filter, mem_insert, mem_erase] at hw ⊢
                rcases hw.1 with h | h
                · exact Or.inl h
                · exact Or.inr ⟨h, hw.2⟩
            _ ≤ ((r.erase z).filter (· ≤ y)).card + 1 := card_insert_le _ _
            _ = (r.filter (· ≤ y)).card := by
                have hzf : z ∈ r.filter (· ≤ y) := mem_filter.mpr ⟨hzr, hzy⟩
                rw [filter_erase, card_erase_of_mem hzf]
                have := card_pos.mpr ⟨z, hzf⟩; omega

/-- The first row below `a` is bounded by a chain below `a`. -/
lemma row0_chain_lt (hf : WInj f) (k a : ℕ) :
    ∃ as : List (ℕ × ℕ), as.Pairwise (fun x z => x.1 < z.1 ∧ x.2 < z.2) ∧
      (∀ x ∈ as, f x.1 = some x.2 ∧ x.1 < k ∧ x.2 < a) ∧
      (((st f k).getD 0 ∅).filter (· < a)).card ≤ as.length := by
  set r := (st f k).getD 0 ∅
  by_cases hne : (r.filter (· < a)).Nonempty
  · set y := (r.filter (· < a)).max' hne
    have hy := mem_filter.mp (max'_mem _ hne)
    obtain ⟨as, h1, h2, h3⟩ := row0_chain hf k y hy.1
    refine ⟨as, h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2.1,
      lt_of_le_of_lt (h2 x hx).2.2 hy.2⟩, le_trans (card_le_card fun z hz => ?_) h3⟩
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, le_max' _ _ (mem_filter.mpr hz)⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hne]; simp

/-- Downward reconstruction: the final tableau and the recording letters determine the word. -/
lemma eq_of_st_rec {f f' : ℕ → Option ℕ} (hf : WInj f) (hf' : WInj f') (K : ℕ)
    (hK : st f K = st f' K) (hr : ∀ i < K, rec f i = rec f' i) :
    ∀ i < K, f i = f' i := by
  have key : ∀ d, d ≤ K → st f (K - d) = st f' (K - d) ∧ ∀ i, K - d ≤ i → i < K → f i = f' i := by
    intro d
    induction d with
    | zero => intro _; exact ⟨by simpa using hK, fun i h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨hst, hfi⟩ := ih (by omega)
      have hk : K - d = K - (d + 1) + 1 := by omega
      set k := K - (d + 1)
      have hrk := hr k (by omega)
      rw [hk] at hst
      rcases h1 : f k with _ | c <;> rcases h2 : f' k with _ | c'
      · rw [st_none h1, st_none h2] at hst
        refine ⟨hst, fun i hi hiK => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [h1, h2]
        · exact hfi i (by omega) hiK
      · rw [rec_none h1, rec_some h2] at hrk; omega
      · rw [rec_some h1, rec_none h2] at hrk; omega
      · rw [st_some h1, st_some h2] at hst
        rw [rec_some h1, rec_some h2] at hrk
        have := ins_inj _ _ _ _ (tab_st hf k) (tab_st hf' k) (not_mem_ent_st hf h1)
          (not_mem_ent_st hf' h2) (Prod.ext hst (by omega))
        refine ⟨this.1, fun i hi hiK => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [h1, h2, this.2]
        · exact hfi i (by omega) hiK
  intro i hi
  exact (key K le_rfl).2 i (by omega) hi

end Word

end TheoremP.RSK
