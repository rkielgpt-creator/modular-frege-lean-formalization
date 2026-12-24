module

public import TheoremP.Count

@[expose] public section

/-!
# Standard pairs and `h_j`

`StdPair n B j`: pairs of lattice words of shapes `(n−j+B, λ)` and `(n−j, λ)`, `λ ⊢ j` — the
pairs of standard tableaux that `h_j` counts.  `card_stdPair : #StdPair n B j = h n B j`.
This is `Count.card_goodPair'` without the goodness condition; the proof is that proof with
`GoodPair` replaced by `StdPair`.

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.StdPairs
open Words Count

/-- Pairs of lattice words of shapes `(n−j+B, λ)` and `(n−j, λ)` with `λ ⊢ j`. -/
def IsStdPair (n B j : ℕ) (wA : Fin (n + B) → ℕ) (wC : Fin n → ℕ) : Prop :=
  j ≤ n ∧ Lattice wA ∧ Lattice wC ∧ (∀ ρ, ρ ≠ 0 → content wA ρ = content wC ρ) ∧
    content wC 0 = n - j ∧ content wA 0 = n - j + B

def StdPair (n B j : ℕ) : Type :=
  {v : (Fin (n + B) → Fin (n + 1)) × (Fin n → Fin (n + 1)) //
    IsStdPair n B j (fun x => (v.1 x : ℕ)) (fun y => (v.2 y : ℕ))}

instance (n B j : ℕ) : Fintype (StdPair n B j) := by unfold StdPair; infer_instance

section
variable {n B j : ℕ} (i : StdPair n B j)

def wA : Fin (n + B) → ℕ := fun x => (i.1.1 x : ℕ)
def wC : Fin n → ℕ := fun y => (i.1.2 y : ℕ)

lemma hjn (i : StdPair n B j) : j ≤ n := i.2.1
lemma latA : Lattice (wA i) := i.2.2.1
lemma latC : Lattice (wC i) := i.2.2.2.1
lemma cont_eq {ρ : ℕ} (h : ρ ≠ 0) : content (wA i) ρ = content (wC i) ρ := i.2.2.2.2.1 ρ h
lemma cont0C : content (wC i) 0 = n - j := i.2.2.2.2.2.1
lemma cont0A : content (wA i) 0 = n - j + B := i.2.2.2.2.2.2

lemma card_tailC : (univ.filter fun y : Fin n => wC i y ≠ 0).card = j := by
  show (univ.filter fun y : Fin n => ¬ wC i y = 0).card = j
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun y => wC i y = 0)
  have h0 : (univ.filter fun y : Fin n => wC i y = 0).card = n - j := cont0C i
  simp only [card_univ, Fintype.card_fin] at h
  have := hjn i
  omega

lemma wC_le (y : Fin n) : wC i y ≤ n := Nat.lt_succ_iff.mp (i.1.2 y).2

lemma content_wC_zero {ρ : ℕ} (h : n < ρ) : content (wC i) ρ = 0 := by
  unfold content; rw [card_eq_zero, filter_eq_empty_iff]
  intro y _ hy; have := wC_le i y; omega

def tl : List ℕ := ((List.range n).map fun ρ => content (wC i) (ρ + 1)).filter (· ≠ 0)

lemma map_pairwise :
    ((List.range n).map fun ρ => content (wC i) (ρ + 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => content_le_of_le (latC i) (by omega)

lemma tl_pairwise : (tl i).Pairwise (· ≥ ·) := List.Pairwise.filter _ (map_pairwise i)

lemma tl_pos : ∀ x ∈ tl i, 0 < x := by
  intro x hx; simp only [tl, List.mem_filter] at hx
  have := hx.2; simp at this; omega

lemma tl_getD (ρ : ℕ) : (tl i).getD ρ 0 = content (wC i) (ρ + 1) := by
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
  refine Eq.trans ?_ (card_tailC i)
  rw [card_eq_sum_card_fiberwise (f := fun y => wC i y - 1) (t := range n)
    (fun y hy => by
      have h0 := (mem_filter.mp hy).2
      have := wC_le i y; exact mem_range.mpr (by simp only; omega))]
  refine sum_congr rfl fun ρ _ => ?_
  unfold content; congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; omega

def shapeOf : Nat.Partition j :=
  ⟨↑(tl i), fun hx => tl_pos i _ hx, by rw [Multiset.sum_coe, tl_sum]⟩

lemma prows_shapeOf : prows (shapeOf i) = tl i :=
  List.Perm.eq_of_pairwise' (prows_pairwise _) (tl_pairwise i)
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (shapeOf i).parts (· ≥ ·)))

lemma cond_shapeOf : pfirst (shapeOf i) ≤ n - j := by
  rw [pfirst_eq, prows_shapeOf, tl_getD, ← cont0C i]
  have := latC i 0 n
  rwa [cnt_N, cnt_N] at this

lemma cfun_C : cfun (n - j) (shapeOf i) = fun ρ => content (wC i) ρ := by
  funext ρ
  cases ρ with
  | zero => simp [cfun, cont0C i]
  | succ ρ => simp only [cfun, List.getD_cons_succ]; rw [prows_shapeOf, tl_getD]

lemma cfun_A : cfun (n - j + B) (shapeOf i) = fun ρ => content (wA i) ρ := by
  funext ρ
  cases ρ with
  | zero => simp [cfun, cont0A i]
  | succ ρ =>
    simp only [cfun, List.getD_cons_succ]; rw [prows_shapeOf, tl_getD, cont_eq i (Nat.succ_ne_zero ρ)]

end

/-- **The number of standard pairs is `h_j`.** -/
theorem card_stdPair (B : ℕ) {n j : ℕ} (hjn : j ≤ n) :
    Fintype.card (StdPair n B j) = h n B j := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := shapeOf) (t := univ) (fun _ _ => mem_univ _),
    h]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · rw [← card_LW_cfun q (a := n - j + B) (N := n + B) (R := n + 1) (by omega) (by omega)
      (by omega), ← card_LW_cfun q (a := n - j) (N := n) (R := n + 1) (by omega) (by omega)
      (by omega), ← card_product]
    refine card_bij' (fun i _ => (i.1.1, i.1.2)) (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_ ?_
    · rw [mem_product] at hv
      obtain ⟨hlA, hcA⟩ := (mem_filter.mp hv.1).2
      obtain ⟨hlC, hcC⟩ := (mem_filter.mp hv.2).2
      refine ⟨hjn, hlA, hlC, fun ρ hρ => ?_, ?_, ?_⟩
      · rw [hcA, hcC]; obtain ⟨ρ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hρ; simp [cfun]
      · rw [hcC]; simp [cfun]
      · rw [hcA]; simp [cfun]
    · intro i hi
      have hi := (mem_filter.mp hi).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, latA i, fun ρ => ?_⟩,
        mem_filter.mpr ⟨mem_univ _, latC i, fun ρ => ?_⟩⟩
      · rw [← hi, cfun_A]; rfl
      · rw [← hi, cfun_C]; rfl
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [mem_product] at hv
      obtain ⟨-, hcC⟩ := (mem_filter.mp hv.2).2
      set i : StdPair n B j := ⟨v, _⟩
      have : tl i = prows q := eq_of_getD (tl_pos i) (prows_pos q) fun ρ => by
        rw [tl_getD]; exact hcC (ρ + 1)
      cases q with
      | mk parts pos sum =>
        simp only [shapeOf, Nat.Partition.mk.injEq, this, prows]
        exact Multiset.sort_eq _ _
    · intro i _; rfl
    · intro v _; rfl
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi; apply hq; rw [← hi]; exact cond_shapeOf i

end TheoremP.StdPairs
