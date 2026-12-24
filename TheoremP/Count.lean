module

public import TheoremP.Words
public import TheoremP.Cited
public import TheoremP.Tableau
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Counting lattice words by the branching rule

`LW N R c` is the set of lattice words of length `N` over the letters `0, …, R−1` with row
lengths `c`.  Removing the last letter gives the branching rule (`card_LW_succ`), which is
the recursion of `numSYT` in `Cited.lean`; so `#LW = numSYT μ` (`card_LW_eq_numSYT`).

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.Count
open Words

variable {N : ℕ}

/-! ### Appending a letter -/

lemma cnt_eq_sum (w : Fin N → ℕ) (ρ a : ℕ) :
    cnt w ρ a = ∑ x : Fin N, if x.val < a ∧ w x = ρ then 1 else 0 := by
  unfold cnt; rw [card_filter]

lemma content_eq_sum (w : Fin N → ℕ) (ρ : ℕ) :
    content w ρ = ∑ x : Fin N, if w x = ρ then 1 else 0 := by
  unfold content; rw [card_filter]

lemma cnt_snoc (u : Fin N → ℕ) (i ρ a : ℕ) (ha : a ≤ N) :
    cnt (Fin.snoc (α := fun _ => ℕ) u i) ρ a = cnt u ρ a := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  rw [if_neg (by omega), add_zero]

lemma content_snoc (u : Fin N → ℕ) (i ρ : ℕ) :
    content (Fin.snoc (α := fun _ => ℕ) u i) ρ = content u ρ + if i = ρ then 1 else 0 := by
  rw [content_eq_sum, content_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma cnt_of_ge (w : Fin N → ℕ) (ρ a : ℕ) (ha : N ≤ a) : cnt w ρ a = content w ρ := by
  unfold cnt content; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

lemma lattice_snoc (u : Fin N → ℕ) (i : ℕ) :
    Lattice (Fin.snoc (α := fun _ => ℕ) u i) ↔
      Lattice u ∧ ∀ ρ, content (Fin.snoc (α := fun _ => ℕ) u i) (ρ + 1) ≤
        content (Fin.snoc (α := fun _ => ℕ) u i) ρ := by
  constructor
  · intro h
    refine ⟨fun ρ a => ?_, fun ρ => ?_⟩
    · by_cases ha : a ≤ N
      · have := h ρ a; rwa [cnt_snoc _ _ _ _ ha, cnt_snoc _ _ _ _ ha] at this
      · have := h ρ N
        rw [cnt_snoc _ _ _ _ le_rfl, cnt_snoc _ _ _ _ le_rfl] at this
        rwa [cnt_of_ge _ _ _ (by omega), cnt_of_ge _ _ _ (by omega), ← cnt_N, ← cnt_N]
    · have := h ρ (N + 1); rwa [cnt_N, cnt_N] at this
  · rintro ⟨hu, hc⟩ ρ a
    by_cases ha : a ≤ N
    · rw [cnt_snoc _ _ _ _ ha, cnt_snoc _ _ _ _ ha]; exact hu ρ a
    · rw [cnt_of_ge _ _ _ (by omega), cnt_of_ge _ _ _ (by omega)]; exact hc ρ

/-! ### Lattice words with given row lengths -/

/-- Lattice words of length `N`, letters `< R`, row lengths `c`. -/
def LW (N R : ℕ) (c : ℕ → ℕ) : Finset (Fin N → Fin R) :=
  univ.filter fun w => Lattice (fun x => (w x : ℕ)) ∧ ∀ ρ, content (fun x => (w x : ℕ)) ρ = c ρ

lemma val_snoc {R : ℕ} (u : Fin N → Fin R) (i : Fin R) :
    (fun x => ((Fin.snoc (α := fun _ => Fin R) u i x : Fin R) : ℕ)) =
      Fin.snoc (α := fun _ => ℕ) (fun x => (u x : ℕ)) (i : ℕ) := by
  funext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · simp
  · simp

lemma antitone_of_mem {R : ℕ} {c : ℕ → ℕ} {w : Fin N → Fin R} (hw : w ∈ LW N R c) (ρ : ℕ) :
    c (ρ + 1) ≤ c ρ := by
  obtain ⟨hl, hc⟩ := (mem_filter.mp hw).2
  rw [← hc, ← hc]; exact content_anti hl ρ

/-- **The branching rule** for lattice words: remove the last letter. -/
theorem card_LW_succ (R : ℕ) (c : ℕ → ℕ) :
    (LW (N + 1) R c).card = ∑ i : Fin R,
      if 1 ≤ c i ∧ ∀ ρ, c (ρ + 1) ≤ c ρ then (LW N R (Function.update c i (c i - 1))).card
      else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun w => w (Fin.last N)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  have hcont : ∀ (u : Fin N → Fin R) ρ,
      content (fun x => ((Fin.snoc (α := fun _ => Fin R) u i x : Fin R) : ℕ)) ρ =
        content (fun x => (u x : ℕ)) ρ + if (i : ℕ) = ρ then 1 else 0 := by
    intro u ρ; rw [val_snoc, content_snoc]
  split_ifs with hci
  · refine card_bij' (fun w _ => Fin.init w) (fun u _ => Fin.snoc (α := fun _ => Fin R) u i)
      ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw, hlast⟩ := mem_filter.mp hw
      obtain ⟨hl, hc⟩ := (mem_filter.mp hw).2
      have hw' : w = Fin.snoc (α := fun _ => Fin R) (Fin.init w) i := by
        rw [← hlast]; exact (Fin.snoc_init_self w).symm
      rw [hw', val_snoc] at hl
      have hc' : ∀ ρ, content (fun x => ((Fin.snoc (α := fun _ => Fin R) (Fin.init w) i x :
          Fin R) : ℕ)) ρ = c ρ := by rw [← hw']; exact hc
      refine mem_filter.mpr ⟨mem_univ _, ((lattice_snoc _ _).mp hl).1, fun ρ => ?_⟩
      have := hc' ρ; rw [hcont] at this
      by_cases h : (i : ℕ) = ρ
      · subst h; simp only [if_true] at this; simp [Function.update]; omega
      · rw [if_neg h, add_zero] at this
        rw [Function.update_of_ne (Ne.symm h)]; exact this
    · intro u hu
      obtain ⟨hl, hc⟩ := (mem_filter.mp hu).2
      have hcc : ∀ ρ, content (fun x => ((Fin.snoc (α := fun _ => Fin R) u i x : Fin R) : ℕ))
          ρ = c ρ := by
        intro ρ; rw [hcont, hc]
        by_cases h : (i : ℕ) = ρ
        · subst h; simp; omega
        · rw [if_neg h, add_zero, Function.update_of_ne (Ne.symm h)]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, hcc⟩, by simp⟩
      rw [val_snoc, lattice_snoc]
      refine ⟨hl, fun ρ => ?_⟩
      rw [← val_snoc, hcc, hcc]; exact hci.2 ρ
    · intro w hw
      obtain ⟨-, hlast⟩ := mem_filter.mp hw
      rw [← hlast]; exact Fin.snoc_init_self w
    · intro u _; exact Fin.init_snoc _ _
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hlast
    apply hci
    have hw' : w = Fin.snoc (α := fun _ => Fin R) (Fin.init w) i := by
      rw [← hlast]; exact (Fin.snoc_init_self w).symm
    obtain ⟨hl, hc⟩ := (mem_filter.mp hw).2
    refine ⟨?_, antitone_of_mem hw⟩
    have := hc i
    rw [hw', hcont] at this
    simp at this; omega

lemma LW_zero (R : ℕ) : (LW 0 R fun _ => 0).card = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext w
  simp only [LW, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext x; exact x.elim0
  · intro _
    refine ⟨fun ρ a => by simp [cnt], fun ρ => by simp [content]⟩

lemma LW_empty_of_not_antitone {R : ℕ} {c : ℕ → ℕ} (h : ¬ ∀ ρ, c (ρ + 1) ≤ c ρ) :
    (LW N R c).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw; exact h (antitone_of_mem hw)

/-! ### Row-length lists -/

/-- A row-length list, read with zero padding, is weakly decreasing. -/
def Anti (μ : List ℕ) : Prop := ∀ ρ, μ.getD (ρ + 1) 0 ≤ μ.getD ρ 0

lemma sum_eq_sum_getD : ∀ (l : List ℕ) (L : ℕ), l.length ≤ L →
    l.sum = ∑ ρ ∈ range L, l.getD ρ 0
  | [], L, _ => by simp
  | a :: t, L, h => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at h; omega⟩
    rw [sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_eq_sum_getD t L' (by simp at h; omega)]; ring

lemma Anti.le_zero {μ : List ℕ} (h : Anti μ) : ∀ ρ, μ.getD ρ 0 ≤ μ.getD 0 0
  | 0 => le_rfl
  | ρ + 1 => (h ρ).trans (Anti.le_zero h ρ)

lemma Anti.tail {a : ℕ} {t : List ℕ} (h : Anti (a :: t)) : Anti t := fun ρ => h (ρ + 1)

lemma getD_filter : ∀ (l : List ℕ), Anti l → ∀ ρ, (l.filter (· ≠ 0)).getD ρ 0 = l.getD ρ 0
  | [], _, ρ => by simp
  | a :: t, hl, ρ => by
    by_cases ha : a = 0
    · subst ha
      have hz : ∀ ρ, (0 :: t).getD ρ 0 = 0 := fun ρ => Nat.le_zero.mp (hl.le_zero ρ)
      rw [List.filter_cons_of_neg (by simp), getD_filter t hl.tail, hz]
      have := hz (ρ + 1); simpa using this
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases ρ with
      | zero => simp
      | succ ρ => simp only [List.getD_cons_succ]; exact getD_filter t hl.tail ρ

lemma getD_set (μ : List ℕ) {i : ℕ} (hi : i < μ.length) (v : ℕ) (ρ : ℕ) :
    (μ.set i v).getD ρ 0 = Function.update (fun ρ => μ.getD ρ 0) i v ρ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Function.update]
  by_cases h : ρ = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

/-- **`numSYT` counts lattice words** (the branching rule, with fuel). -/
theorem card_LW_eq_sytAux (R : ℕ) : ∀ (k : ℕ) (μ : List ℕ), μ.sum = k → Anti μ →
    μ.length ≤ R → (LW k R fun ρ => μ.getD ρ 0).card = sytAux k μ
  | 0, μ, hs, _, hR => by
    have hz : (fun ρ => μ.getD ρ 0) = fun _ => 0 := by
      funext ρ
      rw [sum_eq_sum_getD μ (max R (ρ + 1)) (hR.trans (le_max_left _ _)),
        Finset.sum_eq_zero_iff] at hs
      exact hs ρ (mem_range.mpr (by omega))
    rw [hz, LW_zero]; rfl
  | k + 1, μ, hs, ha, hR => by
    rw [card_LW_succ, sytAux, if_neg (by omega)]
    set c : ℕ → ℕ := fun ρ => μ.getD ρ 0 with hc
    have hanti : ∀ ρ, c (ρ + 1) ≤ c ρ := ha
    have hsumc : ∑ ρ ∈ range R, c ρ = k + 1 := by rw [← sum_eq_sum_getD μ R hR, hs]
    have hzero : ∀ ρ, μ.length ≤ ρ → c ρ = 0 := fun ρ h => by
      simp [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    rw [Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ c i ∧ ∀ ρ, c (ρ + 1) ≤ c ρ then
      (LW k R (Function.update c i (c i - 1))).card else 0) R]
    symm
    calc _ = ∑ i : Fin μ.length, (fun i : ℕ => if c (i + 1) < c i then sytAux k
          ((μ.set i (c i - 1)).filter (· ≠ 0)) else 0) i := by
          refine Fintype.sum_congr _ _ fun i => ?_
          have : μ[i] = c i := by simp [hc, List.getD_eq_getElem?_getD]
          rw [this]
      _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ => if c (i + 1) < c i then sytAux k
          ((μ.set i (c i - 1)).filter (· ≠ 0)) else 0) _
    symm
    rw [← sum_subset (range_subset_range.mpr hR)]
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i < μ.length := mem_range.mp hi
      by_cases hlt : c (i + 1) < c i
      · have h1 : 1 ≤ c i := by omega
        rw [if_pos ⟨h1, hanti⟩, if_pos hlt]
        set μ' := (μ.set i (c i - 1)).filter (· ≠ 0)
        have hupd : ∀ ρ, Function.update c i (c i - 1) (ρ + 1) ≤
            Function.update c i (c i - 1) ρ := by
          intro ρ
          by_cases h2 : ρ = i
          · subst h2; rw [Function.update_of_ne (by omega), Function.update_self]; omega
          · by_cases h1 : ρ + 1 = i
            · have := hanti ρ
              rw [h1] at this ⊢; rw [Function.update_self, Function.update_of_ne h2]; omega
            · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hanti ρ
        have hset : Anti (μ.set i (c i - 1)) := fun ρ => by
          rw [getD_set μ hi', getD_set μ hi']; exact hupd ρ
        have hget : (fun ρ => μ'.getD ρ 0) = Function.update c i (c i - 1) := by
          funext ρ; rw [getD_filter _ hset, getD_set μ hi']
        have hlen : μ'.length ≤ R :=
          (List.length_filter_le _ _).trans (by rw [List.length_set]; exact hR)
        have hsum : μ'.sum = k := by
          rw [sum_eq_sum_getD μ' R hlen]
          simp only [fun ρ => congrFun hget ρ]
          have hiR : i ∈ range R := mem_range.mpr (hi'.trans_le hR)
          rw [sum_update_of_mem hiR]
          have := add_sum_erase _ c hiR
          rw [sdiff_singleton_eq_erase]; omega
        rw [← hget]
        exact card_LW_eq_sytAux R k μ' hsum (fun ρ => by
          rw [congrFun hget, congrFun hget]; exact hupd ρ) hlen
      · rw [if_neg hlt]
        split_ifs with h1
        · apply LW_empty_of_not_antitone
          intro h; have := h i
          simp only [Function.update, show i + 1 ≠ i by omega, dite_false, dite_true] at this
          omega
        · rfl
    · intro i _ hi
      have := hzero i (by simpa using hi)
      rw [if_neg (by omega)]

/-- `#LW = numSYT`. -/
theorem card_LW_eq_numSYT (R : ℕ) (μ : List ℕ) (ha : Anti μ) (hR : μ.length ≤ R) :
    (LW μ.sum R fun ρ => μ.getD ρ 0).card = numSYT μ :=
  card_LW_eq_sytAux R _ μ rfl ha hR

/-! ### List facts -/

lemma anti_of_pairwise : ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → Anti l
  | [], _ => fun ρ => by simp
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    intro ρ
    cases ρ with
    | zero =>
      cases t with
      | nil => simp
      | cons b t => simpa using h.1 b (by simp)
    | succ ρ => simpa using anti_of_pairwise h.2 ρ

lemma eq_of_getD : ∀ {l l' : List ℕ}, (∀ x ∈ l, 0 < x) → (∀ x ∈ l', 0 < x) →
    (∀ ρ, l.getD ρ 0 = l'.getD ρ 0) → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: t, _, h', h => by have := h 0; have := h' b (by simp); simp_all
  | a :: t, [], h, _, e => by have := e 0; have := h a (by simp); simp_all
  | a :: t, b :: t', h, h', e => by
    have hab : a = b := by simpa using e 0
    have ht : t = t' := eq_of_getD (fun x hx => h x (by simp [hx]))
      (fun x hx => h' x (by simp [hx])) (fun ρ => by simpa using e (ρ + 1))
    rw [hab, ht]

lemma length_le_sum : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    have := h a (by simp)
    have := length_le_sum (l := t) (fun x hx => h x (by simp [hx]))
    simp; omega

lemma prows_pairwise {j : ℕ} (q : Nat.Partition j) : (prows q).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

lemma prows_pos {j : ℕ} (q : Nat.Partition j) : ∀ x ∈ prows q, 0 < x :=
  fun x hx => q.parts_pos ((Multiset.mem_sort _).mp hx)

lemma prows_sum {j : ℕ} (q : Nat.Partition j) : (prows q).sum = j := by
  have := congrArg Multiset.sum (Multiset.sort_eq q.parts (· ≥ ·))
  rw [Multiset.sum_coe] at this
  rw [prows, this, q.parts_sum]

lemma pfirst_eq {j : ℕ} (q : Nat.Partition j) : pfirst q = (prows q).getD 0 0 := by
  unfold pfirst; cases prows q <;> rfl

/-- The row lengths `(a, λ)` as a function. -/
def cfun (a : ℕ) {j : ℕ} (q : Nat.Partition j) : ℕ → ℕ := fun ρ => (a :: prows q).getD ρ 0

lemma anti_cons {j : ℕ} (q : Nat.Partition j) {a : ℕ} (ha : pfirst q ≤ a) : Anti (a :: prows q) := by
  intro ρ
  cases ρ with
  | zero => simpa [pfirst_eq] using ha
  | succ ρ => simpa using anti_of_pairwise (prows_pairwise q) ρ

lemma card_LW_cfun {j : ℕ} (q : Nat.Partition j) {a N R : ℕ} (ha : pfirst q ≤ a)
    (hN : a + j = N) (hR : j + 1 ≤ R) : (LW N R (cfun a q)).card = numSYT (a :: prows q) := by
  have hs : (a :: prows q).sum = N := by simp [prows_sum, ← hN]
  subst hs
  refine card_LW_eq_numSYT R _ (anti_cons q ha) ?_
  have := length_le_sum (prows_pos q); rw [prows_sum] at this; simp; omega

/-! ### Good pairs by shape -/

section GoodPairs
open Tableau Tableau.GoodPair
variable {n B j : ℕ} (i : GoodPair n B j)

lemma wC_le (y : Fin n) : i.wC y ≤ n := Nat.lt_succ_iff.mp (i.1.2 y).2

lemma content_wC_zero {ρ : ℕ} (h : n < ρ) : content i.wC ρ = 0 := by
  unfold content; rw [card_eq_zero, filter_eq_empty_iff]
  intro y _ hy; have := wC_le i y; omega

/-- The tail row lengths `λ`, read off `C`. -/
def tl : List ℕ := ((List.range n).map fun ρ => content i.wC (ρ + 1)).filter (· ≠ 0)

lemma map_pairwise :
    ((List.range n).map fun ρ => content i.wC (ρ + 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => content_le_of_le i.latC (by omega)

lemma tl_pairwise : (tl i).Pairwise (· ≥ ·) := List.Pairwise.filter _ (map_pairwise i)

lemma tl_pos : ∀ x ∈ tl i, 0 < x := by
  intro x hx; simp only [tl, List.mem_filter] at hx
  have := hx.2; simp at this; omega

lemma tl_getD (ρ : ℕ) : (tl i).getD ρ 0 = content i.wC (ρ + 1) := by
  rw [tl, getD_filter _ (anti_of_pairwise (map_pairwise i))]
  by_cases h : ρ < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_none (by simpa using h)]
    exact (content_wC_zero i (by omega)).symm

lemma tl_length : (tl i).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

lemma tl_sum : (tl i).sum = j := by
  rw [sum_eq_sum_getD (tl i) n (tl_length i)]
  simp only [tl_getD]
  refine Eq.trans ?_ i.card_tailC
  rw [card_eq_sum_card_fiberwise (f := fun y => i.wC y - 1) (t := range n)
    (fun y hy => by
      have h0 := (mem_filter.mp hy).2
      have := wC_le i y; exact mem_range.mpr (by simp only; omega))]
  refine sum_congr rfl fun ρ _ => ?_
  unfold content; congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; omega

/-- The shape of a good pair. -/
def shapeOf : Nat.Partition j :=
  ⟨↑(tl i), fun hx => tl_pos i _ hx, by rw [Multiset.sum_coe, tl_sum]⟩

lemma prows_shapeOf : prows (shapeOf i) = tl i :=
  List.Perm.eq_of_pairwise' (prows_pairwise _) (tl_pairwise i)
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (shapeOf i).parts (· ≥ ·)))

lemma cond_shapeOf : pfirst (shapeOf i) + 2 * (B - 1) ≤ n - j := by
  rw [pfirst_eq, prows_shapeOf, tl_getD]; exact i.good

lemma cfun_C : cfun (n - j) (shapeOf i) = fun ρ => content i.wC ρ := by
  funext ρ
  cases ρ with
  | zero => simp [cfun, i.cont0C]
  | succ ρ => simp only [cfun, List.getD_cons_succ]; rw [prows_shapeOf, tl_getD]

lemma cfun_A : cfun (n - j + B) (shapeOf i) = fun ρ => content i.wA ρ := by
  funext ρ
  cases ρ with
  | zero => simp [cfun, i.cont0A]
  | succ ρ =>
    simp only [cfun, List.getD_cons_succ]; rw [prows_shapeOf, tl_getD, i.cont_eq (Nat.succ_ne_zero ρ)]

end GoodPairs

/-- **The number of good standard pairs is `h_j^{good}`.** -/
theorem card_goodPair' (B : ℕ) {n j : ℕ} (hjn : j ≤ n) :
    Fintype.card (Tableau.GoodPair n B j) = hGood n B (2 * (B - 1)) j := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := shapeOf) (t := univ) (fun _ _ => mem_univ _),
    hGood]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · rw [← card_LW_cfun q (a := n - j + B) (N := n + B) (R := n + 1) (by omega) (by omega)
      (by omega), ← card_LW_cfun q (a := n - j) (N := n) (R := n + 1) (by omega) (by omega)
      (by omega), ← card_product]
    refine card_bij' (fun i _ => (i.1.1, i.1.2)) (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_ ?_
    · rw [mem_product] at hv
      obtain ⟨hlA, hcA⟩ := (mem_filter.mp hv.1).2
      obtain ⟨hlC, hcC⟩ := (mem_filter.mp hv.2).2
      refine ⟨hjn, hlA, hlC, fun ρ hρ => ?_, ?_, ?_, ?_⟩
      · rw [hcA, hcC]; obtain ⟨ρ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hρ; simp [cfun]
      · rw [hcC]; simp [cfun]
      · rw [hcA]; simp [cfun]
      · rw [hcC]; simp only [cfun, List.getD_cons_succ]; rw [← pfirst_eq]; exact hq.1
    · intro i hi
      have hi := (mem_filter.mp hi).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, i.latA, fun ρ => ?_⟩,
        mem_filter.mpr ⟨mem_univ _, i.latC, fun ρ => ?_⟩⟩
      · rw [← hi, cfun_A]; rfl
      · rw [← hi, cfun_C]; rfl
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [mem_product] at hv
      obtain ⟨-, hcC⟩ := (mem_filter.mp hv.2).2
      set i : Tableau.GoodPair n B j := ⟨v, _⟩
      have : tl i = prows q := eq_of_getD (tl_pos i) (prows_pos q) fun ρ => by
        rw [tl_getD]; exact hcC (ρ + 1)
      cases q with
      | mk parts pos sum =>
        simp only [shapeOf, Nat.Partition.mk.injEq, this, prows]
        exact Multiset.sort_eq _ _
    · intro i _; rfl
    · intro v _; rfl
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi; apply hq; rw [← hi]; exact ⟨cond_shapeOf i, hjn⟩

end TheoremP.Count
