module

public import TheoremP.Cited
public import TheoremP.CitedStraightening
public import TheoremP.Triangular
public import TheoremP.CitedOrdering
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Riis's normalized rectangle design

Riis, *Degree profiles of uniform polynomial consequences*, Lemma 14.1 and §14.4
(Zenodo 23965838). The long side is the row set in `TheoremP.Matching`.
-/

noncomputable section

open Classical Finset

namespace TheoremP
open Matching Functional

namespace Riis

variable {m n d : ℕ} {K : Type*} [Field K]

/-- The value on a nonmatching is extended by zero. With this convention the
two extension identities can be written as sums over the whole opposite side. -/
structure Moments (f : Finset (E m n) → K) (d : ℕ) : Prop where
  empty : f ∅ = 1
  invalid : ∀ M, ¬ IsMatching M → f M = 0
  row : ∀ M, IsMatching M → M.card < d → ∀ i, Free M (.inl i) →
    ∑ j, f (insert (i, j) M) = f M
  col : ∀ M, IsMatching M → M.card < d → ∀ j, Free M (.inr j) →
    ∑ i, f (insert (i, j) M) = f M

/-- The linear functional associated to the moments kills every generator
of `R d` and has value one on the empty matching. -/
theorem Moments.toDesign {f : Finset (E m n) → K} (hf : Moments f d) :
    ∃ L : Alg K m n →ₗ[K] K, L (bas K ∅) = 1 ∧ Design L d := by
  let L : Alg K m n →ₗ[K] K := Finsupp.linearCombination K f
  have hb (M : Finset (E m n)) : L (bas K M) = f M := by
    simp [L, bas, Finsupp.linearCombination_single]
  have hx (M : Finset (E m n)) (e : E m n) :
      L (xmul K e (bas K M)) = f (insert e M) := by
    by_cases h : IsMatching (insert e M)
    · simpa only [bas, xmul_single, ite_eq_left h] using hb (insert e M)
    · simp only [bas, xmul_single, ite_eq_right h, map_zero, hf.invalid _ h]
  refine ⟨L, (hb _).trans hf.empty, ?_⟩
  · intro M w hm hc hw
    rw [rho, map_sub, hb, map_sum, sub_eq_zero]
    simp only [hx]
    cases w with
    | inl i =>
      rw [Functional.Blocks.sum_edgesAt_row]
      exact (hf.row M hm hc i hw).symm
    | inr j =>
      rw [Functional.Blocks.sum_edgesAt_col]
      exact (hf.col M hm hc j hw).symm

theorem Moments.not_mem {f : Finset (E m n) → K} (hf : Moments f d) :
    bas K (∅ : Finset (E m n)) ∉ R K d := by
  obtain ⟨L, hL, hD⟩ := hf.toDesign
  have hker : R K (m := m) (n := n) d ≤ LinearMap.ker L := by
    rw [R, Submodule.span_le]
    rintro _ ⟨M, w, hm, hc, hw, rfl⟩
    exact hD M w hm hc hw
  intro h
  have h0 := LinearMap.mem_ker.mp (hker h)
  rw [hL] at h0
  exact one_ne_zero h0

/-- Evaluation at the identity permutation on a square board. -/
def diagonal (K : Type*) [Field K] (M : Finset (E n n)) : K :=
  if ∀ e ∈ M, e.1 = e.2 then 1 else 0

lemma diagonal_moments (K : Type*) [Field K] (n d : ℕ) :
    Moments (diagonal K (n := n)) d := by
  constructor
  · simp [diagonal]
  · intro M hm
    apply ite_eq_right
    intro h
    apply hm
    intro e he f hf
    rw [h e he, h f hf]
  · intro M _ _ i _
    rw [sum_eq_single i]
    · simp [diagonal]
    · intro j _ hne
      simp [diagonal, Ne.symm hne]
    · simp
  · intro M _ _ j _
    rw [sum_eq_single j]
    · simp [diagonal]
    · intro i _ hne
      simp [diagonal, hne]
    · simp

lemma square_functional (K : Type*) [Field K] {m n : ℕ} (h : m = n) (d : ℕ) :
    ∃ L : Alg K m n →ₗ[K] K, L (bas K ∅) = 1 ∧ Design L d := by
  subst m
  exact (diagonal_moments K n d).toDesign

/-! ## Separating the empty terminal on the square

Instead of counting all square permutations, use the already established
triangular pairing, specialized to surplus zero. The spare square has an
actual permutation, so this argument uses no rectangular design. -/

open Module

variable {p : ℕ} [Fact p.Prime]

lemma square_lower (p : ℕ) [Fact p.Prime] {j n t : ℕ} (hjn : j ≤ n) :
    h n 0 j ≤ layerDim p n n j t := by
  have hc : Fintype.card (Tableau.GoodPair n 0 j) = h n 0 j := by
    rw [Count.card_goodPair' 0 hjn]
    simp [hGood, h, hjn]
  choose φ hφ1 hφD using fun i : Tableau.GoodPair n 0 j =>
    square_functional (ZMod p) (m := i.blocks.ms) (n := i.blocks.ns) i.blocks_ms_eq t
  rw [← hc]
  refine card_le_layerDim p (fun i => i.blocks.D (φ i)) (fun i => i.P (ZMod p))
    (fun i => i.P_mem _) ?_ ?_ ?_
  · intro k
    have hR : R (ZMod p) t ≤ LinearMap.ker (k.blocks.D (φ k)) :=
      Blocks.annihilate (φ k) (hφD k) (by omega)
    unfold below
    split_ifs with h0
    · exact hR
    · exact sup_le (Blocks.vanish_below (φ k) (j - 1) (by rw [k.blocks_layer]; omega)) hR
  · intro i
    rw [i.D_P_self (φ i) (hφ1 i)]
    exact one_ne_zero
  · intro k i hki
    by_cases e : k = i
    · exact le_of_eq e
    · exact le_of_lt (Tableau.GoodPair.lt_iff_key.mpr
        (Tableau.GoodPair.key_lt_of_support e (i.support_of_ne k (φ k) hki)))

lemma square_inf (p : ℕ) [Fact p.Prime] {j n t : ℕ} (hj : 1 ≤ j)
    (hjt : j ≤ t) (hjn : j ≤ n) :
    (A (ZMod p) (m := n) (n := n) (j - 1) ⊔ R (ZMod p) t) ⊓ spanTerm (ZMod p) j = ⊥ := by
  set X := A (ZMod p) (m := n) (n := n) (j - 1) ⊔ R (ZMod p) t with hX
  set S := spanTerm (ZMod p) (m := n) (n := n) j with hS
  have hrank : finrank (ZMod p) S ≤ h n 0 j := by
    have hSeq : S = Submodule.span (ZMod p) ↑((termSet n n j).image (bas (ZMod p))) := by
      rw [hS, spanTerm]
      congr 1
      ext x
      simp only [termSet, coe_image, coe_filter, mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨T, h1, h2, h3, rfl⟩; exact ⟨T, ⟨h1, h2, h3⟩, rfl⟩
      · rintro ⟨T, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨T, h1, h2, h3, rfl⟩
    rw [hSeq]
    exact ((finrank_span_finset_le_card (R := ZMod p) _).trans card_image_le).trans
      (TermCount.card_termSet_le n 0 j)
  have hle : A (ZMod p) (m := n) (n := n) j ⊔ R (ZMod p) t ≤ X ⊔ S := by
    refine sup_le ?_ (le_sup_left.trans' le_sup_right)
    rw [A, Submodule.span_le]
    rintro _ ⟨M, hM, hc, rfl⟩
    by_cases hcj : M.card ≤ j - 1
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (bas_mem_A hM hcj))
    · have hcard : M.card = j := by omega
      have hs := bas_mem_span_terminal (K := ZMod p) (wt M) M rfl hM hcard
      have hN : Nsub (ZMod p) (m := n) (n := n) j ≤ X :=
        sup_le_sup le_rfl (R_mono hjt)
      exact (sup_le_sup_right hN S) hs
  have hlo := square_lower p (t := t) hjn
  rw [layerDim, ite_eq_right (show j ≠ 0 by omega), ← hX] at hlo
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X S
  have h3 := Submodule.finrank_mono (show X ⊓ S ≤ S from inf_le_right)
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Relations and positive terminal layers through the specified size. -/
def tower (K : Type*) [Field K] (n t : ℕ) : ℕ → Submodule K (Alg K n n)
  | 0 => R K t
  | j + 1 => tower K n t j ⊔ spanTerm K (j + 1)

lemma tower_le (K : Type*) [Field K] (n t j : ℕ) :
    tower K n t j ≤ A K j ⊔ R K t := by
  induction j with
  | zero => exact le_sup_right
  | succ j ih =>
    rw [tower]
    refine sup_le (ih.trans (sup_le_sup_right (A_mono (by omega)) _)) ?_
    rw [spanTerm, Submodule.span_le]
    rintro _ ⟨M, hm, hc, _, rfl⟩
    exact Submodule.mem_sup_left (bas_mem_A hm hc.le)

lemma rel_le_tower (K : Type*) [Field K] (n t j : ℕ) :
    R K t ≤ tower K n t j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans le_sup_left

lemma term_le_tower (K : Type*) [Field K] {u j : ℕ} (n t : ℕ) (hu : 1 ≤ u) (huj : u ≤ j) :
    spanTerm K u ≤ tower K n t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [tower]
    by_cases h : u = j + 1
    · rw [h]; exact le_sup_right
    · exact (ih (by omega)).trans le_sup_left

lemma empty_not_mem_tower (p : ℕ) [Fact p.Prime] {t n : ℕ} (htn : t ≤ n) :
    ∀ j ≤ t, bas (ZMod p) ∅ ∉ tower (ZMod p) n t j := by
  intro j
  induction j with
  | zero => exact fun _ => (diagonal_moments (ZMod p) n t).not_mem
  | succ j ih =>
    intro hj h
    rw [tower, Submodule.mem_sup] at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hy0 : y = 0 := by
      let X := A (ZMod p) (m := n) (n := n) j ⊔ R (ZMod p) t
      have he : bas (ZMod p) ∅ ∈ X :=
        Submodule.mem_sup_left (bas_mem_A (by simp [IsMatching]) (by simp))
      have hyX : y ∈ X := by
        rw [← hxy] at he
        simpa using X.sub_mem he (tower_le _ _ _ _ hx)
      have hz : y ∈ X ⊓ spanTerm (ZMod p) (j + 1) := ⟨hyX, hy⟩
      have hinf : X ⊓ spanTerm (ZMod p) (j + 1) = ⊥ :=
        by simpa only [X, Nat.add_sub_cancel] using square_inf p (j := j + 1) (n := n) (t := t) (by omega) hj (hj.trans htn)
      rw [hinf] at hz
      exact (Submodule.mem_bot _).mp hz
    rw [hy0, add_zero] at hxy
    subst x
    exact ih (by omega) hx

/-- On a square there is a normalized functional annihilating both the
relations and every nonempty terminal matching through size `d`. -/
theorem square_dual (p : ℕ) [Fact p.Prime] {n d : ℕ} (hd : d ≤ n) :
    ∃ L : Alg (ZMod p) n n →ₗ[ZMod p] ZMod p, L (bas (ZMod p) ∅) = 1 ∧
      tower (ZMod p) n d d ≤ LinearMap.ker L := by
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (empty_not_mem_tower p hd d le_rfl) (Module.Projective.of_free)
  refine ⟨(f (bas (ZMod p) ∅))⁻¹ • f, by simp [hf], ?_⟩
  intro x hx
  have h0 : f x = 0 := by
    have h := Submodule.mem_map_of_mem (f := f) hx
    rw [hfS] at h
    exact (Submodule.mem_bot _).mp h
  simp [h0]

/-! ## Straightening with a bound on the number of old rows

In Riis's equation (65), group the histories by a set of reserved appended
rows. A matching can also use unreserved old rows. To do descending induction
on the number of reserved rows, we need the exchange lemma with an extra
bound on the number of old rows used. We state it with additive edge costs.
For the row step each old row costs one. After transposing, each old column
costs one. The chain expansion and strict weight drop are unchanged. -/

section Exchange

variable {j ℓ : ℕ} {cost : E m n → ℕ} {price : Fin n → ℕ}
variable {L : Alg K m n →ₗ[K] K}

/-- On a layer of size `j` all lower moments have already been killed. -/
def ColumnZero (L : Alg K m n →ₗ[K] K) (cost : E m n → ℕ) (price : Fin n → ℕ)
    (ℓ j : ℕ) : Prop :=
  ∀ M : Finset (E m n), IsMatching M → M.card < j →
    ∀ c, Free M (.inr c) → M.sum cost + price c ≤ ℓ →
      L (Y K c univ (bas K M)) = 0

lemma kill_univ (hL : ColumnZero L cost price ℓ j)
    (hp : ∀ u c, cost (u,c) ≤ price c) (U : Finset (Fin m)) (c : Fin n) :
    ∀ (cs : List (Fin n)) (M : Finset (E m n)), IsMatching M → c ∉ cs → Free M (.inr c) →
      M.card + cs.length < j → M.sum cost + (cs.map price).sum + price c ≤ ℓ →
      L (Y K c univ (prodY K U cs (bas K M))) = 0
  | [], M, hM, _, hc, hj, hℓ =>
      hL M hM (by simpa using hj) c hc (by simpa using hℓ)
  | a :: cs, M, hM, hn, hc, hj, hℓ => by
      simp only [List.mem_cons, not_or] at hn
      simp only [List.length_cons] at hj
      simp only [List.map_cons, List.sum_cons] at hℓ
      rw [prodY_cons, map_sum, map_sum]
      refine sum_eq_zero fun u _ => ?_
      rw [xmul_bas]
      split_ifs with h
      · apply kill_univ hL hp U c cs (insert (u,a) M) h hn.2
        · intro e he
          rcases mem_insert.mp he with rfl | he
          · exact Ne.symm hn.1
          · exact hc e he
        · have := card_insert_le (u,a) M
          omega
        · have hcost := hp u a
          by_cases ha : (u,a) ∈ M
          · rw [insert_eq_of_mem ha]; omega
          · rw [sum_insert ha]
            change cost (u,a) + M.sum cost + (cs.map price).sum + price c ≤ ℓ
            omega
      · simp

lemma exchange (hL : ColumnZero L cost price ℓ j)
    (hp : ∀ u c, cost (u,c) ≤ price c) (U : Finset (Fin m)) :
    ∀ (cs : List (Fin n)) (P₀ : Finset (E m n)) (B : Finset (Fin m)),
      IsMatching P₀ → cs.Nodup → (∀ c ∈ cs, Free P₀ (.inr c)) → P₀.card + cs.length ≤ j →
      P₀.sum cost + (cs.map price).sum ≤ ℓ →
      Disjoint U B → (∀ i ∈ B, Free P₀ (.inl i)) →
      (∀ i : Fin m, i ∉ U → i ∉ B → ¬ Free P₀ (.inl i)) → B.card < cs.length →
      L (prodY K U cs (bas K P₀)) = 0
  | [], _, _, _, _, _, _, _, _, _, _, hB => absurd hB (by simp)
  | c :: cs, P₀, B, hP, hnd, hfree, hcard, hℓ, hUB, hBfree, hrest, hB => by
      simp only [List.length_cons] at hcard hB
      have hc : Free P₀ (.inr c) := hfree c (by simp)
      have hnd' : cs.Nodup := (List.nodup_cons.mp hnd).2
      have hcn : c ∉ cs := (List.nodup_cons.mp hnd).1
      set y := prodY K U cs (bas K P₀) with hy
      -- split `univ = U ∪ B ∪ rest`
      have hsplit : Y K c univ y = Y K c U y + Y K c B y + Y K c (univ \ (U ∪ B)) y := by
        simp only [Y_apply]
        rw [← sum_union hUB, ← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ _)]
      have hrest0 : Y K c (univ \ (U ∪ B)) y = 0 := by
        rw [Y_apply]
        refine sum_eq_zero fun i hi => ?_
        simp only [mem_sdiff, mem_univ, mem_union, not_or, true_and] at hi
        rw [hy, xmul_prodY, xmul_bas_row_used (hrest i hi.1 hi.2) hc, map_zero]
      have hBmem : L (Y K c B y) = 0 := by
        rw [Y_apply, map_sum]
        refine sum_eq_zero fun i hi => ?_
        have hi' := hBfree i hi
        rw [hy, xmul_prodY, xmul_bas, ite_eq_left (isMatching_insert hP hi' hc)]
        have hnot : (i, c) ∉ P₀ := fun h => hc _ h (by simp [At])
        refine exchange hL hp U cs (insert (i, c) P₀) (B.erase i) (isMatching_insert hP hi' hc)
          hnd' ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro c' hc' e he
          rw [mem_insert] at he
          rcases he with rfl | he
          · simp only [At]; intro h; exact hcn (h ▸ hc')
          · exact hfree c' (List.mem_cons_of_mem _ hc') e he
        · rw [card_insert_of_notMem hnot]; omega
        · rw [sum_insert hnot]
          change cost (i,c) + P₀.sum cost + (cs.map price).sum ≤ ℓ
          simp only [List.map_cons, List.sum_cons] at hℓ
          have := hp i c
          omega
        · exact disjoint_of_subset_right (erase_subset _ _) hUB
        · intro i' hi'' e he
          rw [mem_erase] at hi''
          rw [mem_insert] at he
          rcases he with rfl | he
          · simp only [At]; exact fun h => hi''.1 h.symm
          · exact hBfree i' hi''.2 e he
        · intro i' h1 h2
          rw [not_free_iff]
          by_cases hii : i' = i
          · exact ⟨(i, c), mem_insert_self _ _, by simp [At, hii]⟩
          · have h2' : i' ∉ B := fun h => h2 (mem_erase.mpr ⟨hii, h⟩)
            obtain ⟨e, he, hat⟩ := not_free_iff.mp (hrest i' h1 h2')
            exact ⟨e, mem_insert_of_mem he, hat⟩
        · rw [card_erase_of_mem hi]
          have := card_pos.mpr ⟨i, hi⟩
          omega
      have huniv : L (Y K c univ y) = 0 := by
        apply kill_univ hL hp U c cs P₀ hP hcn hc (by omega)
        simp only [List.map_cons, List.sum_cons] at hℓ
        omega
      have : prodY K U (c :: cs) (bas K P₀) = Y K c univ y - Y K c B y := by
        simp only [prodY, LinearMap.comp_apply]
        rw [hsplit, hrest0]; abel
      rw [this, map_sub, huniv, hBmem, sub_zero]

/-- The bounded version of `Matching.row_step`. -/
lemma reduce_row (hL : ColumnZero L cost price ℓ j)
    (hp : ∀ u c, cost (u,c) ≤ price c) {P : Finset (E m n)} (hP : IsMatching P) (hcard : P.card = j)
    (b : ℕ) (as : List (E m n)) (hch : IsChain as) (has : ∀ x ∈ as, x ∈ P ∧ x.1.val < b)
    (hfail : b < as.length + (P.filter fun x => x.1.val < b).card)
    (hcost : P.sum cost ≤ ℓ) (heq : ∀ x ∈ as, cost x = price x.2)
    (hlow : ∀ Q : Finset (E m n), IsMatching Q → Q.card = j → wt Q < wt P →
      L (bas K Q) = 0) : L (bas K P) = 0 := by
  have hnd := hch.nodup
  set A := as.toFinset with hA
  have hAP : A ⊆ P := fun x hx => (has x (List.mem_toFinset.mp hx)).1
  set P₀ := P \ A with hP₀
  have hP₀m : IsMatching P₀ := hP.mono sdiff_subset
  have hPeq : P₀ ∪ A = P := sdiff_union_of_subset hAP
  have hAcard : A.card = as.length := List.toFinset_card_of_nodup hnd
  have hP₀card : P₀.card + as.length = j := by
    rw [hP₀, card_sdiff_of_subset hAP, hAcard, hcard]
    have := card_le_card hAP; omega
  -- every edge of the chain is free in `P₀`
  have hfreeA : ∀ x ∈ as, Free P₀ (.inl x.1) ∧ Free P₀ (.inr x.2) := by
    intro x hx
    have hxP := (has x hx).1
    have hx0 : x ∉ P₀ := by
      rw [hP₀, mem_sdiff]; push Not; intro _; exact List.mem_toFinset.mpr hx
    exact free_of_sdiff hP (sdiff_subset) hxP hx0
  set U := A.image Prod.fst ∪ univ.filter (fun i : Fin m => b ≤ i.val ∧ Free P (.inl i))
    with hU
  set B := univ.filter (fun i : Fin m => i.val < b ∧ Free P (.inl i)) with hB
  have hrowA : ∀ x ∈ as, x.1 ∈ U := fun x hx =>
    mem_union_left _ (mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
  -- the exchange lemma kills `∏ Y · [P₀]`
  have hkill : L (prodY K U (as.map Prod.snd) (bas K P₀)) = 0 := by
    refine exchange hL hp U (as.map Prod.snd) P₀ B hP₀m hch.nodup_snd ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact (hfreeA x hx).2
    · simp [hP₀card]
    · have hsum : ((as.map Prod.snd).map price).sum = A.sum cost := by
        rw [List.map_map, hA, List.sum_toFinset _ hnd]
        exact congrArg List.sum (List.map_congr_left fun x hx => (heq x hx).symm)
      rw [hsum, hP₀, sum_sdiff hAP]
      exact hcost
    · rw [disjoint_left]
      intro i hiU hiB
      simp only [hB, mem_filter, mem_univ, true_and] at hiB
      rw [hU, mem_union] at hiU
      rcases hiU with hi | hi
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        exact hiB.2 x (hAP hx) (by simp [At])
      · simp only [mem_filter, mem_univ, true_and] at hi; omega
    · intro i hi
      simp only [hB, mem_filter, mem_univ, true_and] at hi
      exact hi.2.mono sdiff_subset
    · intro i hiU hiB hfi
      by_cases hfP : Free P (.inl i)
      · by_cases hib : i.val < b
        · exact hiB (by simp [hB, hib, hfP])
        · exact hiU (mem_union_right _ (by simp [hfP]; omega))
      · obtain ⟨e, he, hat⟩ := not_free_iff.mp hfP
        by_cases heA : e ∈ A
        · simp only [At] at hat
          exact hiU (mem_union_left _ (mem_image.mpr ⟨e, heA, hat⟩))
        · exact hfi e (mem_sdiff.mpr ⟨he, heA⟩) hat
    · have h1 := card_free_rows_le hP b
      simp only [List.length_map]
      rw [← hB] at h1
      omega
  -- the chain expansion
  have hexp := prodY_chain (K := K) U as P₀ hP₀m hch hfreeA hrowA (by
    intro u hu _ x hx hux
    rw [hU, mem_union] at hu
    rcases hu with hu | hu
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      exact ⟨y, List.mem_toFinset.mp hy, rfl⟩
    · simp only [mem_filter, mem_univ, true_and] at hu
      have := (has x hx).2
      have : u.val < x.1.val := hux
      omega)
  rw [← hA, hPeq, hP₀card] at hexp
  have hker : spanLow K P j ≤ LinearMap.ker L := by
    rw [spanLow, Submodule.span_le]
    rintro _ ⟨Q,hQ,hQc,hQw,rfl⟩
    exact hlow Q hQ hQc hQw
  have hx := LinearMap.mem_ker.mp (hker hexp)
  rw [map_sub, hkill, zero_sub, neg_eq_zero] at hx
  exact hx

end Exchange

section Bounded

variable {s ℓ j : ℕ}

def old (s : ℕ) (i : Fin m) : ℕ := if i.val < s then 1 else 0

def used (s : ℕ) (M : Finset (E m n)) : ℕ := M.sum (fun e => old s e.1)

lemma used_insert (s : ℕ) {M : Finset (E m n)} {i : Fin m} {c : Fin n} (h : (i,c) ∉ M) :
    used s (insert (i,c) M) = used s M + old s i := by
  unfold used
  rw [sum_insert h, Nat.add_comm]

lemma used_sw (s : ℕ) (M : Finset (E n m)) :
    used s (M.map sw) = M.sum (fun e => old s e.2) := by
  rw [used, sum_map]
  rfl

lemma reduce_layer {L : Alg K m n →ₗ[K] K} (hs : 2 * j ≤ s)
    (hcol : ColumnZero L (fun e => old s e.1) (fun _ => 1) ℓ j)
    (hrow : ∀ M : Finset (E m n), IsMatching M → M.card < j →
      ∀ i, Free M (.inl i) → used s M + old s i ≤ ℓ →
        L (∑ c, xmul K (i,c) (bas K M)) = 0)
    (hterm : ∀ M : Finset (E m n), IsMatching M → M.card = j → Terminal M →
      L (bas K M) = 0)
    (hcut : ∀ M : Finset (E m n), ℓ < used s M → L (bas K M) = 0) :
    ∀ (w : ℕ) (P : Finset (E m n)), wt P = w → IsMatching P → P.card = j →
      L (bas K P) = 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro P hw hP hj
    by_cases hℓ : used s P ≤ ℓ
    · by_cases hT : Terminal P
      · exact hterm P hP hj hT
      unfold Terminal at hT
      rw [not_and_or] at hT
      rcases hT with hT | hT
      · push Not at hT
        obtain ⟨b, as, hch, has, hfail⟩ := hT
        have hb : b < s := by
          have h1 : as.toFinset ⊆ P := fun x hx => (has x (List.mem_toFinset.mp hx)).1
          have h2 := card_le_card h1
          rw [List.toFinset_card_of_nodup hch.nodup] at h2
          have h3 := card_filter_le P (fun x => x.1.val < b)
          omega
        refine reduce_row hcol ?_ hP hj b as hch has hfail hℓ ?_ ?_
        · intro u c
          unfold old
          split <;> omega
        · intro x hx
          exact ite_eq_left (lt_trans (has x hx).2 hb)
        · intro Q hQ hc hwQ
          exact ih (wt Q) (by omega) Q rfl hQ hc
      · push Not at hT
        obtain ⟨b, as, hch, has, hfail⟩ := hT
        have hcol' : ColumnZero (L.comp (tr K)) (fun e : E n m => old s e.2) (old s) ℓ j := by
          intro M hM hc i hi hcost
          rw [LinearMap.comp_apply, Y_apply, map_sum]
          simp only [tr_xmul, tr_bas, sw_apply]
          apply hrow _ (isMatching_map_sw.mpr hM) (by rwa [card_map]) i
          · exact (free_map_sw (w := .inr i)).mpr hi
          · rw [used_sw]; exact hcost
        have hchT : IsChain (as.map sw) := by
          unfold Matching.IsChain at hch ⊢
          rw [List.pairwise_map]
          exact hch.imp fun h => ⟨h.2, h.1⟩
        have hfilt : ((P.map sw).filter fun x => x.1.val < b).card =
            (P.filter fun x => x.2.val < b).card := by
          rw [filter_map, card_map]; rfl
        have hT' : (L.comp (tr K)) (bas K (P.map sw)) = 0 := by
          refine reduce_row hcol' (fun _ _ => le_rfl) (isMatching_map_sw.mpr hP)
            (by rwa [card_map]) b (as.map sw) hchT ?_ ?_ ?_ (fun _ _ => rfl) ?_
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact ⟨mem_map_of_mem _ (has y hy).1, (has y hy).2⟩
          · rw [List.length_map, hfilt]; exact hfail
          · rw [← used_sw, map_sw_map_sw]; exact hℓ
          · intro Q hQ hcard hwQ
            rw [LinearMap.comp_apply, tr_bas]
            apply ih (wt (Q.map sw)) _ _ rfl (isMatching_map_sw.mpr hQ) (by rwa [card_map])
            rw [wt_map_sw] at hwQ ⊢
            omega
        rwa [LinearMap.comp_apply, tr_bas, map_sw_map_sw] at hT'
    · exact hcut _ (lt_of_not_ge hℓ)

end Bounded

/-- A bounded system of homogeneous extension equations with zero terminal
values is identically zero on its domain. -/
lemma vanish {s ℓ d : ℕ} (hs : 2 * d ≤ s) (f : Finset (E m n) → K)
    (hbad : ∀ M, ¬ IsMatching M → f M = 0)
    (ht : ∀ M, IsMatching M → M.card ≤ d → used s M ≤ ℓ → Terminal M → f M = 0)
    (hr : ∀ M, IsMatching M → M.card < d → ∀ i, Free M (.inl i) →
      used s M + old s i ≤ ℓ → ∑ c, f (insert (i,c) M) = f M)
    (hc : ∀ M, IsMatching M → M.card < d → ∀ c, Free M (.inr c) →
      used s M + 1 ≤ ℓ → ∑ i, f (insert (i,c) M) = f M) :
    ∀ M, IsMatching M → M.card ≤ d → used s M ≤ ℓ → f M = 0 := by
  let g := fun M => if used s M ≤ ℓ then f M else 0
  let L : Alg K m n →ₗ[K] K := Finsupp.linearCombination K g
  have hb (M : Finset (E m n)) : L (bas K M) = g M := by
    simp [L, bas, Finsupp.linearCombination_single]
  have hx (M : Finset (E m n)) (i : Fin m) (c : Fin n)
      (hnew : (i,c) ∉ M) (hℓ : used s M + old s i ≤ ℓ) :
      L (xmul K (i,c) (bas K M)) = f (insert (i,c) M) := by
    rw [xmul_bas]
    split_ifs with h
    · rw [hb]
      exact ite_eq_left (by rwa [used_insert s hnew])
    · rw [map_zero, hbad _ h]
  have allj : ∀ j ≤ d, ∀ M, IsMatching M → M.card = j → L (bas K M) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj P hP hsize
      have hlo (M : Finset (E m n)) (hM : IsMatching M) (hcard : M.card < j)
          (hℓ : used s M ≤ ℓ) : f M = 0 := by
        have hz := ih _ hcard (by omega) M hM rfl
        rwa [hb, show g M = f M from ite_eq_left hℓ] at hz
      refine reduce_layer (s := s) (j := j) (ℓ := ℓ) (by omega) ?_ ?_ ?_ ?_
        (wt P) P rfl hP hsize
      · intro M hM hcard c hfree hℓ
        change used s M + 1 ≤ ℓ at hℓ
        rw [Y_apply, map_sum, ← hlo M hM hcard (by omega),
          ← hc M hM (by omega) c hfree hℓ]
        refine sum_congr rfl fun i _ => hx M i c (fun h => hfree _ h rfl) ?_
        have hi : old s i ≤ 1 := by unfold old; split <;> omega
        omega
      · intro M hM hcard i hfree hℓ
        rw [map_sum, ← hlo M hM hcard (by omega),
          ← hr M hM (by omega) i hfree hℓ]
        exact sum_congr rfl fun c _ => hx M i c (fun h => hfree _ h rfl) hℓ
      · intro M hM hcard hT
        rw [hb]
        unfold g
        split_ifs with h
        · exact ht M hM (by omega) h hT
        · rfl
      · intro M hℓ
        rw [hb]
        exact ite_eq_right (not_le.mpr hℓ)
  intro M hM hcard hℓ
  have hz := allj _ hcard M hM rfl
  rwa [hb, show g M = f M from ite_eq_left hℓ] at hz

/-! ## Renaming a set of reserved rows in increasing order -/

section Embeddings

variable {m' s k B : ℕ}

/-- Apply an increasing map to row indices, keeping columns fixed. -/
def edges (e : Fin m ↪o Fin m') : E m n ↪ E m' n :=
  e.toEmbedding.prodMap (Function.Embedding.refl _)

@[simp] lemma edges_apply (e : Fin m ↪o Fin m') (x : E m n) :
    edges e x = (e x.1, x.2) := rfl

lemma matching_map (e : Fin m ↪o Fin m') (M : Finset (E m n)) :
    IsMatching (M.map (edges e)) ↔ IsMatching M := by
  constructor
  · intro h x hx y hy
    have hxy := h _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy)
    simpa only [edges_apply, e.eq_iff_eq] using hxy
  · intro h x hx y hy
    obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_map.mp hy
    simpa only [edges_apply, e.eq_iff_eq] using h x' hx' y' hy'

lemma free_row_map (e : Fin m ↪o Fin m') {M : Finset (E m n)} {i : Fin m}
    (hi : Free M (.inl i)) : Free (M.map (edges e)) (.inl (e i)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact fun h => hi y hy (e.eq_iff_eq.mp h)

lemma free_col_map (e : Fin m ↪o Fin m') {M : Finset (E m n)} {c : Fin n}
    (hc : Free M (.inr c)) : Free (M.map (edges e)) (.inr c) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact hc y hy

lemma embed_ge (e : Fin m ↪o Fin m') (i : Fin m) : i.val ≤ (e i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h : (e ⟨i,by omega⟩).val < (e ⟨i + 1,hi⟩).val := e.strictMono (by exact Nat.lt_succ_self i)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) h)

lemma unmap_list (e : Fin m ↪o Fin m') {M : Finset (E m n)}
    (xs : List (E m' n)) (h : ∀ x ∈ xs, x ∈ M.map (edges e)) :
    ∃ ys : List (E m n), ys.map (edges e) = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,_,hy⟩ := mem_map.mp (h x (by simp))
    obtain ⟨ys,hys⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, by rw [List.map_cons, hy, hys]⟩

lemma chain_map_iff (e : Fin m ↪o Fin m') (xs : List (E m n)) :
    Matching.IsChain (xs.map (edges e)) ↔ Matching.IsChain xs := by
  simp only [Matching.IsChain, List.pairwise_map, edges_apply, e.lt_iff_lt]

lemma terminal_map (e : Fin m ↪o Fin m') {M : Finset (E m n)}
    (h : Terminal M) : Terminal (M.map (edges e)) := by
  constructor
  · intro b xs hch hxs
    obtain ⟨ys,rfl⟩ := unmap_list e xs fun x hx => (hxs x hx).1
    have h0 := h.1 b ys ((chain_map_iff e ys).mp hch) (by
      intro y hy
      have hy' := hxs _ (List.mem_map_of_mem hy)
      exact ⟨by simpa using hy'.1, lt_of_le_of_lt (embed_ge e y.1) hy'.2⟩)
    rw [List.length_map, filter_map, card_map]
    refine le_trans (Nat.add_le_add_left (card_le_card ?_) _) h0
    intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h1, lt_of_le_of_lt (embed_ge e y.1) h2⟩
  · intro b xs hch hxs
    obtain ⟨ys,rfl⟩ := unmap_list e xs fun x hx => (hxs x hx).1
    rw [List.length_map, filter_map, card_map]
    apply h.2 b ys ((chain_map_iff e ys).mp hch)
    intro y hy
    have hy' := hxs _ (List.mem_map_of_mem hy)
    exact ⟨by simpa using hy'.1, hy'.2⟩

/-- Extend an increasing injection on the final segment by the identity on
the initial segment. -/
def liftRows (s : ℕ) (e : Fin k ↪o Fin B) : Fin (s + k) ↪o Fin (s + B) :=
  OrderEmbedding.ofStrictMono
    (Fin.addCases (motive := fun _ => Fin (s + B)) (Fin.castAdd B)
      (fun i => Fin.natAdd s (e i))) (by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.natAdd_lt_natAdd_iff, e.lt_iff_lt]
    · exact id
    · intro _
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · intro h
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · exact id)

@[simp] lemma liftRows_left (e : Fin k ↪o Fin B) (i : Fin s) :
    liftRows s e (Fin.castAdd k i) = Fin.castAdd B i := by
  simp [liftRows, OrderEmbedding.ofStrictMono]

@[simp] lemma liftRows_right (e : Fin k ↪o Fin B) (i : Fin k) :
    liftRows s e (Fin.natAdd s i) = Fin.natAdd s (e i) := by
  simp [liftRows, OrderEmbedding.ofStrictMono]

lemma old_lift (e : Fin k ↪o Fin B) (i : Fin (s + k)) :
    old s (liftRows s e i) = old s i := by
  induction i using Fin.addCases <;> simp [old]

lemma used_lift (e : Fin k ↪o Fin B) (M : Finset (E (s + k) n)) :
    used s (M.map (edges (liftRows s e))) = used s M := by
  rw [used, used, sum_map]
  exact sum_congr rfl fun i _ => old_lift e i.1

end Embeddings

section Slots

variable {s k B : ℕ}

/-- The slots refer to the increasing enumeration of this subset. -/
abbrev Selection (B k : ℕ) := {S : Finset (Fin B) // S.card = k}

def places (S : Selection B k) : Fin k ↪o Fin B := S.val.orderEmbOfFin S.property

lemma places_mem (S : Selection B k) (i : Fin k) : places S i ∈ S.val :=
  orderEmbOfFin_mem S.val S.property i

def dropSlot (T : Selection B (k + 1)) (i : Fin (k + 1)) : Selection B k :=
  ⟨T.val.erase (places T i), by rw [card_erase_of_mem (places_mem T i), T.property]; omega⟩

lemma places_omit (T : Selection B (k + 1)) (i : Fin (k + 1)) :
    (Fin.succAboveOrderEmb i).trans (places T) = places (dropSlot T i) := by
  apply orderEmbOfFin_unique'
  intro j
  apply mem_erase.mpr
  exact ⟨fun h => Fin.succAbove_ne i j ((places T).eq_iff_eq.mp h), places_mem T _⟩

lemma lift_omit (T : Selection B (k + 1)) (i : Fin (k + 1)) :
    (liftRows s (Fin.succAboveOrderEmb i)).trans (liftRows s (places T)) =
      liftRows s (places (dropSlot T i)) := by
  apply RelEmbedding.ext
  intro r
  induction r using Fin.addCases <;>
    simp only [RelEmbedding.trans_apply, liftRows_left, liftRows_right]
  · rw [← places_omit]
    rfl

lemma edges_omit (T : Selection B (k + 1)) (i : Fin (k + 1)) :
    (edges (n := n) (liftRows s (Fin.succAboveOrderEmb i))).trans
       (edges (liftRows s (places T))) = edges (liftRows s (places (dropSlot T i))) := by
  rw [← lift_omit]
  rfl

/-- A set of `k+1` rows with a marked slot is the same as a set of
`k` rows with a marked row outside it. -/
def mark (z : Selection B (k + 1) × Fin (k + 1)) :
    Σ S : Selection B k, {x : Fin B // x ∉ S.val} :=
  ⟨dropSlot z.1 z.2, places z.1 z.2, notMem_erase _ _⟩

lemma mark_bijective (B k : ℕ) : Function.Bijective (mark (B := B) (k := k)) := by
  constructor
  · rintro ⟨T,i⟩ ⟨T',i'⟩ heq
    have hset : dropSlot T i = dropSlot T' i' := congrArg Sigma.fst heq
    have hval : places T i = places T' i' := congrArg (fun z => z.2.val) heq
    have ht : T = T' := by
      apply Subtype.ext
      calc T.val = insert (places T i) (dropSlot T i).val := (insert_erase (places_mem T i)).symm
        _ = insert (places T' i') (dropSlot T' i').val := by rw [hset, hval]
        _ = T'.val := insert_erase (places_mem T' i')
    subst T'
    rw [(places T).eq_iff_eq.mp hval]
  · rintro ⟨S,x,hx⟩
    let T : Selection B (k + 1) := ⟨insert x S.val, by rw [card_insert_of_notMem hx, S.property]⟩
    have hmem : x ∈ Set.range (places T) := by
      rw [places, range_orderEmbOfFin]
      exact mem_insert_self _ _
    obtain ⟨i,hi⟩ := hmem
    have hset : dropSlot T i = S := by
      apply Subtype.ext
      change T.val.erase (places T i) = S.val
      rw [hi]
      exact erase_insert hx
    refine ⟨(T,i), ?_⟩
    apply Sigma.ext hset
    exact Subtype.heq_iff_coe_eq (by simp only [mark, hset, iff_self, implies_true]) |>.mpr hi

lemma sum_mark (g : Selection B k → Fin B → K) :
    (∑ S : Selection B k, ∑ x : {x : Fin B // x ∉ S.val}, g S x) =
      ∑ i : Fin (k + 1), ∑ T : Selection B (k + 1), g (dropSlot T i) (places T i) := by
  have h := Fintype.sum_bijective mark (mark_bijective B k)
    (fun z => g (dropSlot z.1 z.2) (places z.1 z.2))
    (fun z => g z.1 z.2) (fun _ => rfl)
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, sum_comm] at h
  exact h.symm

lemma sum_lift (S : Selection B k) (g : Fin (s + B) → K) :
    (∑ i, g i) = (∑ i, g (liftRows s (places S) i)) +
      ∑ x : {x : Fin B // x ∉ S.val}, g (Fin.natAdd s x) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add (a := s) (b := k), add_assoc]
  simp only [liftRows_left, liftRows_right]
  congr 1
  let _ : Fintype {x : Fin B // x ∈ S.val} := Subtype.fintype _
  have h : (∑ i, g (Fin.natAdd s (places S i))) =
      ∑ x : {x : Fin B // x ∈ S.val}, g (Fin.natAdd s x) :=
    Fintype.sum_equiv (S.val.orderIsoOfFin S.property).toEquiv _ _ (fun _ => rfl)
  rw [h]
  exact (Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S.val)
    (fun x => g (Fin.natAdd s x))).symm

/-- Insert a marked row in the `i`th slot, shifting all subsequent slots by
one and leaving old rows unchanged. -/
def openSlot (s : ℕ) (M : Finset (E (s + k) n)) (i : Fin (k + 1)) (c : Fin n) :
    Finset (E (s + (k + 1)) n) :=
  insert (Fin.natAdd s i,c) (M.map (edges (liftRows s (Fin.succAboveOrderEmb i))))

lemma fresh_slot (M : Finset (E (s + k) n)) (i : Fin (k + 1)) :
    Free (M.map (edges (liftRows s (Fin.succAboveOrderEmb i)))) (.inl (Fin.natAdd s i)) := by
  intro x hx
  obtain ⟨⟨r,c⟩,_,rfl⟩ := mem_map.mp hx
  change liftRows s (Fin.succAboveOrderEmb i) r ≠ Fin.natAdd s i
  induction r using Fin.addCases with
  | left a =>
    rw [liftRows_left]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  | right a =>
    rw [liftRows_right]
    intro h
    exact Fin.succAbove_ne i a (Fin.natAdd_injective _ _ h)

lemma matching_slot {M : Finset (E (s + k) n)} (hM : IsMatching M)
    {c : Fin n} (hc : Free M (.inr c)) (i : Fin (k + 1)) :
    IsMatching (openSlot s M i c) :=
  isMatching_insert ((matching_map _ _).mpr hM) (fresh_slot M i) (free_col_map _ hc)

lemma used_slot (M : Finset (E (s + k) n)) (i : Fin (k + 1)) (c : Fin n) :
    used s (openSlot s M i c) = used s M := by
  rw [openSlot, used_insert s (i := Fin.natAdd s i) (c := c) (fun h => fresh_slot M i _ h rfl), used_lift]
  simp [old]

lemma map_slot (M : Finset (E (s + k) n)) (i : Fin (k + 1)) (c : Fin n)
    (T : Selection B (k + 1)) :
    (openSlot s M i c).map (edges (liftRows s (places T))) =
      insert (Fin.natAdd s (places T i),c)
        (M.map (edges (liftRows s (places (dropSlot T i))))) := by
  rw [openSlot, map_insert, map_map, edges_omit, edges_apply]
  simp only [liftRows_right]

end Slots

/-! ## The omitted rows, Riis (65)

Sum the square functional over all increasing choices of `k` appended rows.
These slots remain reserved even if currently unused. A column identity in
the square splits into terms on the current board and terms in which a new
slot is opened. Summing over the marked slot gives the next aggregate, at
`k+1`. This eliminates the need to record individual reduction paths.
-/

section Aggregate

variable {s k B : ℕ}

def total (s k : ℕ) {B : ℕ} (f : Finset (E (s + B) n) → K)
    (M : Finset (E (s + k) n)) : K :=
  ∑ S : Selection B k, f (M.map (edges (liftRows s (places S))))

variable {f : Finset (E (s + B) n) → K}

lemma total_empty (s k : ℕ) {B : ℕ} (f : Finset (E (s + B) n) → K) :
    total s k f ∅ = (B.choose k : K) * f ∅ := by
  simp [total, Selection, Fintype.card_finset_len, nsmul_eq_mul]

lemma total_invalid (hf : Moments f d) (k : ℕ) (M : Finset (E (s + k) n))
    (hM : ¬ IsMatching M) : total s k f M = 0 := by
  apply sum_eq_zero
  intro S _
  exact hf.invalid _ (fun h => hM ((matching_map _ _).mp h))

lemma total_row (hf : Moments f d) {M : Finset (E (s + k) n)} (hM : IsMatching M)
    (hd : M.card < d) {i : Fin (s + k)} (hi : Free M (.inl i)) :
    ∑ c, total s k f (insert (i,c) M) = total s k f M := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [map_insert, edges_apply]
  exact hf.row _ ((matching_map _ _).mpr hM) (by rwa [card_map]) _ (free_row_map _ hi)

lemma total_col (hf : Moments f d) {M : Finset (E (s + k) n)} (hM : IsMatching M)
    (hd : M.card < d) {c : Fin n} (hc : Free M (.inr c)) :
    total s k f M = (∑ i, total s k f (insert (i,c) M)) +
      ∑ r : Fin (k + 1), total s (k + 1) f (openSlot s M r c) := by
  let G := fun (S : Selection B k) (i : Fin (s + B)) =>
    f (insert (i,c) (M.map (edges (liftRows s (places S)))))
  have hsum : total s k f M = ∑ S : Selection B k, ∑ i, G S i := by
    refine sum_congr rfl fun S _ => ?_
    exact (hf.col _ ((matching_map _ _).mpr hM) (by rwa [card_map]) c
      (free_col_map _ hc)).symm
  rw [hsum]
  have hsplit (S : Selection B k) := sum_lift S (G S)
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_comm, sum_mark (fun S x => G S (Fin.natAdd s x))]
  simp only [total, map_insert, edges_apply, map_slot, G]

lemma total_zero (hf : Moments f d)
    (ht : ∀ M, IsMatching M → 0 < M.card → M.card ≤ d → Terminal M → f M = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ d → (B.choose k : K) = 0)
    (hs : 2 * d ≤ s) (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∀ M, IsMatching M → M.card ≤ d → used s M ≤ d - k → total s k f M = 0 := by
  refine vanish hs (total s k f) (total_invalid hf k) ?_ ?_ ?_
  · intro M hM hsize _ hT
    rcases Nat.eq_zero_or_pos M.card with h0 | hpos
    · rw [card_eq_zero.mp h0, total_empty, hb k hk hkd, zero_mul]
    apply sum_eq_zero
    intro S _
    exact ht _ ((matching_map _ _).mpr hM) (by rwa [card_map]) (by rwa [card_map])
      (terminal_map _ hT)
  · intro M hM hsize i hi _
    exact total_row hf hM hsize hi
  · intro M hM hsize c hc hcost
    have hnext : (∑ r : Fin (k + 1), total s (k + 1) f (openSlot s M r c)) = 0 := by
      refine sum_eq_zero fun r _ => ?_
      apply total_zero hf ht hb hs (k + 1) (by omega) (by omega) _ (matching_slot hM hc r)
      · unfold openSlot
        exact le_trans (card_insert_le _ _) (by rw [card_map]; omega)
      · rw [used_slot]
        omega
    rw [total_col hf hM hsize hc, hnext]
    exact (add_zero _).symm
termination_by d - k
decreasing_by omega

lemma used_le_card (s : ℕ) (M : Finset (E m n)) : used s M ≤ M.card := by
  simp only [used, old, sum_boole, Nat.cast_id]
  exact card_filter_le _ _

/-- With zero slots left, the next aggregate vanishes in the column
equation. This is the restriction to the old rectangle. -/
theorem restrict_moments (hf : Moments f d)
    (ht : ∀ M, IsMatching M → 0 < M.card → M.card ≤ d → Terminal M → f M = 0)
    (hb : ∀ k, 1 ≤ k → k ≤ d → (B.choose k : K) = 0)
    (hs : 2 * d ≤ s) : Moments (total s 0 f) d := by
  refine ⟨?_, total_invalid hf 0, ?_, ?_⟩
  · rw [total_empty, Nat.choose_zero_right, Nat.cast_one, one_mul, hf.empty]
  · intro M hM hsize i hi
    exact total_row hf hM hsize hi
  · intro M hM hsize c hc
    have hnext : (∑ r : Fin (0 + 1), total s (0 + 1) f (openSlot s M r c)) = 0 := by
      refine sum_eq_zero fun r _ => ?_
      apply total_zero hf ht hb hs 1 le_rfl (by omega) _ (matching_slot hM hc r)
      · unfold openSlot
        exact le_trans (card_insert_le _ _) (by rw [card_map]; omega)
      · rw [used_slot]
        exact le_trans (used_le_card _ _) (by omega)
    rw [total_col hf hM hsize hc, hnext]
    exact (add_zero _).symm

end Aggregate

/-- The interior coefficients of a prime-power binomial are zero modulo
the prime. Use `(k+1) * choose (n+1) (k+1) = (n+1) * choose n k`. -/
lemma choose_zero (p : ℕ) [hp : Fact p.Prime] (a k : ℕ)
    (hk : 1 ≤ k) (hk' : k < p ^ a) : ((p ^ a).choose k : ZMod p) = 0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  by_contra h
  have hcop := (hp.out.coprime_iff_not_dvd.mpr h).pow_left a
  have hdiv : p ^ a ∣ (p ^ a).choose k * k := by
    generalize p ^ a = N at *
    cases N with
    | zero => omega
    | succ N =>
      cases k with
      | zero => omega
      | succ k =>
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_right _ _
  exact (not_le.mpr hk') (Nat.le_of_dvd hk (hcop.dvd_of_dvd_mul_left hdiv))

/-- Read the normalized square dual as a function on all edge sets. -/
theorem square_moments (p : ℕ) [Fact p.Prime] {n d : ℕ} (hd : d ≤ n) :
    ∃ f : Finset (E n n) → ZMod p, Moments f d ∧
      ∀ M, IsMatching M → 0 < M.card → M.card ≤ d → Terminal M → f M = 0 := by
  obtain ⟨L,hL,hker⟩ := square_dual p hd
  let f := fun M => if IsMatching M then L (bas (ZMod p) M) else 0
  have hx (M : Finset (E n n)) (e : E n n) :
      L (xmul (ZMod p) e (bas (ZMod p) M)) = f (insert e M) := by
    rw [xmul_bas]
    unfold f
    split_ifs <;> simp
  have hsum (M : Finset (E n n)) (hM : IsMatching M) (hc : M.card < d) (w : Vtx n n)
      (hw : Free M w) : ∑ e ∈ edgesAt w, f (insert e M) = f M := by
    have hr : rho (ZMod p) M w ∈ R (ZMod p) d :=
      Submodule.subset_span ⟨M,w,hM,hc,hw,rfl⟩
    have h := LinearMap.mem_ker.mp (hker (rel_le_tower _ _ _ _ hr))
    rw [rho, map_sub, map_sum, sub_eq_zero] at h
    simp only [hx] at h
    exact h.symm.trans (ite_eq_left hM).symm
  refine ⟨f, ⟨?_,?_,?_,?_⟩, ?_⟩
  · exact (ite_eq_left (show IsMatching (∅ : Finset (E n n)) by simp [IsMatching])).trans hL
  · intro M hM
    exact ite_eq_right hM
  · intro M hM hc i hi
    have h := hsum M hM hc (.inl i) hi
    rwa [Blocks.sum_edgesAt_row] at h
  · intro M hM hc c hfree
    have h := hsum M hM hc (.inr c) hfree
    rwa [Blocks.sum_edgesAt_col] at h
  · intro M hM hpos hc hT
    have ht : bas (ZMod p) M ∈ spanTerm (ZMod p) M.card :=
      Submodule.subset_span ⟨M,hM,rfl,hT,rfl⟩
    have h := LinearMap.mem_ker.mp (hker (term_le_tower _ _ _ hpos hc ht))
    exact (ite_eq_left hM).trans h

end Riis

/-- Riis, Lemma 14.1 and §14.4, in the precise form used on the matching
board. Work with the short side as rows for restriction and transpose once. -/
theorem riisDesign : RiisDesign := by
  intro p hp a s _ hs
  have hB : 0 < p ^ a := pow_pos hp.out.pos a
  obtain ⟨f,hf,ht⟩ := Riis.square_moments p (n := s + p ^ a) (d := p ^ a - 1) (by omega)
  have hb : ∀ k, 1 ≤ k → k ≤ p ^ a - 1 → ((p ^ a).choose k : ZMod p) = 0 :=
    fun k hk hkd => Riis.choose_zero p a k hk (by omega)
  have hm := Riis.restrict_moments hf ht hb hs
  intro h
  have htr := tr_R (K := ZMod p) (m := s + p ^ a) (n := s) (p ^ a - 1)
    (Submodule.mem_map_of_mem (f := tr (ZMod p)) h)
  rw [tr_bas, map_empty] at htr
  exact hm.not_mem htr

end TheoremP
