module

public import TheoremP.EvalAlgebra
public import TheoremP.Cited
public import TheoremP.Count
public import TheoremP.RSK
public import TheoremP.StdPairCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Straightening (Izgarshev §4.1) proved over every field

The cited input `Straightening` says `dim I_{j,t}/I_{j−1,t} ≤ h_j`.  Following
`lines/L5-ac0p-frege/STRAIGHTENING-FP.md`:

* **Exchange lemma** `prodY_mem_N` (STRAIGHTENING-FP Lemma 2): with column operators
  `Y c U = ∑_{u ∈ U} x_{(u,c)}`, if the rows outside `U` are either in `B` or used, and
  `|B|` is smaller than the number of columns, then `∏_c Y c U · [P₀]` lies in `A_{j−1} + R_j`.
* **Row and column steps** `row_step`, `col_step` (Lemma 3, Riis's step) and **spanning**
  `bas_mem_span_terminal` (Theorem 4): terminal `j`-matchings span modulo `A_{j−1} + R_j`.
  Hence `layerDim_le_card_termSet`.
* **Counting** `TermCount.card_termSet_le`: at most `h_j` terminal `j`-matchings, by
  Schensted insertion into pairs of lattice words (`RSK.lean`, `StdPairCount.lean`).  Only
  this upper bound is needed, so no RSK bijection or symmetry theorem is used.
* **`straightening_holds : Straightening`**, the cited input exactly as stated in
  `Cited.lean` (`B = p^a`).  `Cited.lean` itself is not edited.

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.Matching

variable {m n : ℕ} {K : Type*} [CommRing K]

/-! ## Basics -/

lemma xmul_bas (e : E m n) (M : Finset (E m n)) :
    xmul K e (bas K M) = if IsMatching (insert e M) then bas K (insert e M) else 0 := by
  simp [bas, xmul_single]

lemma xmul_comm (e f : E m n) : (xmul K e).comp (xmul K f) = (xmul K f).comp (xmul K e) := by
  apply Finsupp.lhom_ext'
  intro M
  apply LinearMap.ext_ring
  simpa [bas] using xmul_comm_single (K := K) e f M

lemma isMatching_insert {P : Finset (E m n)} (hP : IsMatching P) {i : Fin m} {c : Fin n}
    (hi : Free P (.inl i)) (hc : Free P (.inr c)) : IsMatching (insert (i, c) P) := by
  intro e he f hf
  rw [mem_insert] at he hf
  rcases he with rfl | he <;> rcases hf with rfl | hf
  · simp
  · have h1 := hi f hf; have h2 := hc f hf
    simp only [At] at h1 h2
    constructor <;> intro h <;> [exact absurd h.symm h1; exact absurd h.symm h2]
  · have h1 := hi e he; have h2 := hc e he
    simp only [At] at h1 h2
    constructor <;> intro h <;> [exact absurd h h1; exact absurd h h2]
  · exact hP e he f hf

lemma not_free_iff {P : Finset (E m n)} {w : Vtx m n} : ¬ Free P w ↔ ∃ e ∈ P, At w e := by
  simp [Free]

/-- `x_{(i,c)} [P] = 0` when the row `i` is used by an edge of `P` not at `c`. -/
lemma xmul_bas_row_used {P : Finset (E m n)} {i : Fin m} {c : Fin n}
    (hi : ¬ Free P (.inl i)) (hc : Free P (.inr c)) : xmul K (i, c) (bas K P) = 0 := by
  obtain ⟨e, he, hei⟩ := not_free_iff.mp hi
  rw [xmul_bas, if_neg]
  refine not_matching_of_at (w := .inl i) (mem_insert_self _ _) (mem_insert_of_mem he)
    (by simp [At]) hei ?_
  intro h; subst h; exact hc _ he (by simp [At])

/-! ## Column operators -/

variable (K) in
/-- `Y c U = ∑_{u ∈ U} x_{(u,c)}`. -/
def Y (c : Fin n) (U : Finset (Fin m)) : Alg K m n →ₗ[K] Alg K m n :=
  ∑ u ∈ U, xmul K (u, c)

variable (K) in
/-- `∏_{c ∈ cs} Y c U`, outermost first. -/
def prodY (U : Finset (Fin m)) : List (Fin n) → (Alg K m n →ₗ[K] Alg K m n)
  | [] => LinearMap.id
  | c :: cs => (Y K c U).comp (prodY U cs)

lemma Y_apply (c : Fin n) (U : Finset (Fin m)) (x : Alg K m n) :
    Y K c U x = ∑ u ∈ U, xmul K (u, c) x := by
  simp [Y, LinearMap.sum_apply]

lemma xmul_Y (e : E m n) (c : Fin n) (U : Finset (Fin m)) (x : Alg K m n) :
    xmul K e (Y K c U x) = Y K c U (xmul K e x) := by
  simp only [Y_apply, map_sum]
  refine sum_congr rfl fun u _ => ?_
  exact LinearMap.congr_fun (xmul_comm e (u, c)) x

lemma xmul_prodY (e : E m n) (U : Finset (Fin m)) :
    ∀ (cs : List (Fin n)) (x : Alg K m n),
      xmul K e (prodY K U cs x) = prodY K U cs (xmul K e x)
  | [], x => rfl
  | c :: cs, x => by
      simp only [prodY, LinearMap.comp_apply]
      rw [xmul_Y, xmul_prodY e U cs x]

lemma prodY_cons (U : Finset (Fin m)) (c : Fin n) (cs : List (Fin n)) (x : Alg K m n) :
    prodY K U (c :: cs) x = ∑ u ∈ U, prodY K U cs (xmul K (u, c) x) := by
  simp only [prodY, LinearMap.comp_apply, Y_apply]
  exact sum_congr rfl fun u _ => xmul_prodY _ U cs x

lemma Y_mem_A {c : Fin n} {U : Finset (Fin m)} {s : ℕ} {x : Alg K m n} (hx : x ∈ A K s) :
    Y K c U x ∈ A K (s + 1) := by
  rw [Y_apply]; exact Submodule.sum_mem _ fun u _ => xmul_mem_A _ hx

lemma prodY_mem_A (U : Finset (Fin m)) :
    ∀ (cs : List (Fin n)) {s : ℕ} {x : Alg K m n}, x ∈ A K s →
      prodY K U cs x ∈ A K (s + cs.length)
  | [], s, x, hx => by simpa [prodY] using hx
  | c :: cs, s, x, hx => by
      simp only [prodY, LinearMap.comp_apply, List.length_cons]
      have := Y_mem_A (c := c) (U := U) (prodY_mem_A U cs hx)
      rwa [← add_assoc]

/-! ## The exchange lemma -/

variable (K) in
/-- `A_{j−1} + R_j`: the kernel of `A_j → W_j / T_j`. -/
def Nsub (j : ℕ) : Submodule K (Alg K m n) := A K (j - 1) ⊔ R K j

lemma bas_mem_A {M : Finset (E m n)} (hM : IsMatching M) {s : ℕ} (h : M.card ≤ s) :
    bas K M ∈ A K s := Submodule.subset_span ⟨M, hM, h, rfl⟩

/-- A column relation: `Y c univ [Q] ∈ A_{j−1} + R_j` for a matching with `|Q| < j`. -/
lemma Y_univ_bas_mem {j : ℕ} {Q : Finset (E m n)} (hQ : IsMatching Q) (hj : Q.card + 1 ≤ j)
    (c : Fin n) : Y K c univ (bas K Q) ∈ Nsub K j := by
  have hA : bas K Q ∈ A K (j - 1) := bas_mem_A hQ (by omega)
  by_cases hfree : Free Q (.inr c)
  · have hsum : ∑ e ∈ edgesAt (.inr c : Vtx m n), xmul K e (bas K Q) =
        Y K c univ (bas K Q) := by
      rw [Y_apply]
      refine Finset.sum_nbij' (fun e => e.1) (fun u => (u, c)) ?_ ?_ ?_ ?_ ?_ <;>
        simp_all [edgesAt, At]
    have hr : rho K Q (.inr c) ∈ R K j :=
      Submodule.subset_span ⟨Q, .inr c, hQ, by omega, hfree, rfl⟩
    have : Y K c univ (bas K Q) = bas K Q - rho K Q (.inr c) := by
      rw [rho, hsum]; abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hA) (Submodule.mem_sup_right hr)
  · obtain ⟨e₀, he₀, hat⟩ := not_free_iff.mp hfree
    simp only [At] at hat
    have : Y K c univ (bas K Q) = bas K Q := by
      rw [Y_apply, sum_eq_single e₀.1]
      · have : ((e₀.1, c) : E m n) = e₀ := Prod.ext rfl hat.symm
        rw [this, xmul_bas, insert_eq_of_mem he₀, if_pos hQ]
      · intro u _ hu
        rw [xmul_bas, if_neg]
        refine not_matching_of_at (w := .inr c) (mem_insert_self _ _) (mem_insert_of_mem he₀)
          (by simp [At]) (by simp [At, hat]) ?_
        intro h; exact hu (congrArg Prod.fst h)
      · simp
    rw [this]; exact Submodule.mem_sup_left hA

lemma Y_univ_mem {j : ℕ} (hj : 1 ≤ j) (c : Fin n) {x : Alg K m n} (hx : x ∈ A K (j - 1)) :
    Y K c univ x ∈ Nsub K j := by
  have : Submodule.map (Y K c univ) (A K (m := m) (n := n) (j - 1)) ≤ Nsub K j := by
    rw [A, Submodule.map_span_le]
    rintro _ ⟨M, hM, hc, rfl⟩
    exact Y_univ_bas_mem hM (by omega) c
  exact this ⟨x, hx, rfl⟩

/-- **The exchange lemma** (STRAIGHTENING-FP, Lemma 2 as used in Lemma 3). -/
theorem prodY_mem_N (j : ℕ) (U : Finset (Fin m)) :
    ∀ (cs : List (Fin n)) (P₀ : Finset (E m n)) (B : Finset (Fin m)),
      IsMatching P₀ → cs.Nodup → (∀ c ∈ cs, Free P₀ (.inr c)) → P₀.card + cs.length ≤ j →
      Disjoint U B → (∀ i ∈ B, Free P₀ (.inl i)) →
      (∀ i : Fin m, i ∉ U → i ∉ B → ¬ Free P₀ (.inl i)) → B.card < cs.length →
      prodY K U cs (bas K P₀) ∈ Nsub K j
  | [], _, _, _, _, _, _, _, _, _, hB => absurd hB (by simp)
  | c :: cs, P₀, B, hP, hnd, hfree, hcard, hUB, hBfree, hrest, hB => by
      simp only [List.length_cons] at hcard hB
      have hc : Free P₀ (.inr c) := hfree c (by simp)
      have hnd' : cs.Nodup := (List.nodup_cons.mp hnd).2
      have hcn : c ∉ cs := (List.nodup_cons.mp hnd).1
      set y := prodY K U cs (bas K P₀) with hy
      have hyA : y ∈ A K (j - 1) := by
        have := prodY_mem_A (K := K) U cs (bas_mem_A (K := K) hP le_rfl)
        exact A_mono (by omega) this
      -- split `univ = U ∪ B ∪ rest`
      have hsplit : Y K c univ y = Y K c U y + Y K c B y + Y K c (univ \ (U ∪ B)) y := by
        simp only [Y_apply]
        rw [← sum_union hUB, ← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ _)]
      have hrest0 : Y K c (univ \ (U ∪ B)) y = 0 := by
        rw [Y_apply]
        refine sum_eq_zero fun i hi => ?_
        simp only [mem_sdiff, mem_univ, mem_union, not_or, true_and] at hi
        rw [hy, xmul_prodY, xmul_bas_row_used (hrest i hi.1 hi.2) hc, map_zero]
      have hBmem : Y K c B y ∈ Nsub K j := by
        rw [Y_apply]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi' := hBfree i hi
        rw [hy, xmul_prodY, xmul_bas, if_pos (isMatching_insert hP hi' hc)]
        have hnot : (i, c) ∉ P₀ := fun h => hc _ h (by simp [At])
        refine prodY_mem_N j U cs (insert (i, c) P₀) (B.erase i) (isMatching_insert hP hi' hc)
          hnd' ?_ ?_ ?_ ?_ ?_ ?_
        · intro c' hc' e he
          rw [mem_insert] at he
          rcases he with rfl | he
          · simp only [At]; intro h; exact hcn (h ▸ hc')
          · exact hfree c' (List.mem_cons_of_mem _ hc') e he
        · rw [card_insert_of_notMem hnot]; omega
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
      have huniv : Y K c univ y ∈ Nsub K j := Y_univ_mem (by omega) c hyA
      have : prodY K U (c :: cs) (bas K P₀) = Y K c univ y - Y K c B y := by
        simp only [prodY, LinearMap.comp_apply]
        rw [hsplit, hrest0]; abel
      rw [this]; exact Submodule.sub_mem _ huniv hBmem

/-! ## Weights, chains, terminal matchings -/

/-- Riis's weight: `wt P = ∑_{x ∈ P} C^{m+n−x₁−x₂}` with `C = mn + 1`. -/
def wt (P : Finset (E m n)) : ℕ := ∑ x ∈ P, (m * n + 1) ^ (m + n - x.1.val - x.2.val)

/-- Replacing edges by edges of larger coordinate sum, keeping one edge `e` out, lowers
the weight. -/
lemma wt_lt {P Q : Finset (E m n)} {e : E m n} (heP : e ∈ P) (heQ : e ∉ Q)
    (hx : ∀ x ∈ Q \ P, e.1.val + e.2.val < x.1.val + x.2.val) : wt Q < wt P := by
  set C := m * n + 1 with hC
  set s := m + n - e.1.val - e.2.val with hs
  have he1 := e.1.2; have he2 := e.2.2
  have hs1 : 1 ≤ s := by omega
  have hQ : wt Q = wt (Q ∩ P) + wt (Q \ P) := by
    unfold wt; rw [sum_inter_add_sum_sdiff]
  have hP : wt P = wt (P ∩ Q) + wt (P \ Q) := by
    unfold wt; rw [sum_inter_add_sum_sdiff]
  have hdiff : wt (Q \ P) < C ^ s := by
    have hle : ∀ x ∈ Q \ P, C ^ (m + n - x.1.val - x.2.val) ≤ C ^ (s - 1) := by
      intro x hxQ
      have := hx x hxQ; have := x.1.2; have := x.2.2
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : wt (Q \ P) ≤ (Q \ P).card * C ^ (s - 1) := by
      unfold wt
      have := sum_le_card_nsmul (Q \ P) _ _ hle
      simpa using this
    have h2 : (Q \ P).card < C := by
      have := card_le_univ (Q \ P)
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      omega
    have h3 : C ^ s = C * C ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc wt (Q \ P) ≤ (Q \ P).card * C ^ (s - 1) := h1
      _ < C * C ^ (s - 1) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = C ^ s := h3.symm
  have hsingle : C ^ s ≤ wt (P \ Q) := by
    unfold wt
    exact single_le_sum (f := fun x : E m n => C ^ (m + n - x.1.val - x.2.val))
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨heP, heQ⟩)
  rw [hQ, hP, inter_comm]; omega

/-- A chain: rows and columns both strictly increase along the list. -/
def IsChain (as : List (E m n)) : Prop := as.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2)

/-- Riis's terminal matchings: every chain in a row (column) prefix is no longer than the
number of free rows (columns) in that prefix. -/
def Terminal (P : Finset (E m n)) : Prop :=
  (∀ b : ℕ, ∀ as : List (E m n), IsChain as → (∀ x ∈ as, x ∈ P ∧ x.1.val < b) →
      as.length + (P.filter fun x => x.1.val < b).card ≤ b) ∧
  (∀ b : ℕ, ∀ as : List (E m n), IsChain as → (∀ x ∈ as, x ∈ P ∧ x.2.val < b) →
      as.length + (P.filter fun x => x.2.val < b).card ≤ b)

lemma IsChain.nodup {as : List (E m n)} (h : IsChain as) : as.Nodup :=
  h.imp fun hxy e => by subst e; exact lt_irrefl _ hxy.1

lemma IsChain.nodup_snd {as : List (E m n)} (h : IsChain as) : (as.map Prod.snd).Nodup := by
  unfold IsChain at h
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun hxy e => by rw [e] at hxy; exact lt_irrefl _ hxy.2

lemma free_of_sdiff {P₀ Q : Finset (E m n)} (hQ : IsMatching Q) (hsub : P₀ ⊆ Q) {x : E m n}
    (hx : x ∈ Q) (hx0 : x ∉ P₀) : Free P₀ (.inl x.1) ∧ Free P₀ (.inr x.2) := by
  constructor
  · intro e he hat
    simp only [At] at hat
    have := (hQ e (hsub he) x hx).mp hat
    exact hx0 (by rw [show x = e from Prod.ext hat.symm this.symm]; exact he)
  · intro e he hat
    simp only [At] at hat
    have := (hQ e (hsub he) x hx).mpr hat
    exact hx0 (by rw [show x = e from Prod.ext this.symm hat.symm]; exact he)

/-! ## Expanding `∏ Y` along a chain -/

variable (K) in
/-- Matchings `Q ⊇ P₀` obtained by adding one edge in each column of `cs`, rows in `U`. -/
def spanGood (P₀ : Finset (E m n)) (U : Finset (Fin m)) (cs : List (Fin n)) :
    Submodule K (Alg K m n) :=
  Submodule.span K {x | ∃ Q, IsMatching Q ∧ P₀ ⊆ Q ∧ Q.card = P₀.card + cs.length ∧
    (∀ y ∈ Q \ P₀, y.1 ∈ U ∧ y.2 ∈ cs) ∧ x = bas K Q}

lemma prodY_mem_spanGood (U : Finset (Fin m)) :
    ∀ (cs : List (Fin n)) (P₀ : Finset (E m n)), IsMatching P₀ → cs.Nodup →
      (∀ c ∈ cs, Free P₀ (.inr c)) → prodY K U cs (bas K P₀) ∈ spanGood K P₀ U cs
  | [], P₀, hP, _, _ =>
      Submodule.subset_span ⟨P₀, hP, subset_refl _, by simp, by simp, by simp [prodY]⟩
  | c :: cs, P₀, hP, hnd, hfree => by
      have hc : Free P₀ (.inr c) := hfree c (by simp)
      have hnd' : cs.Nodup := (List.nodup_cons.mp hnd).2
      have hcn : c ∉ cs := (List.nodup_cons.mp hnd).1
      rw [prodY_cons]
      refine Submodule.sum_mem _ fun u hu => ?_
      by_cases hfu : Free P₀ (.inl u)
      · have hM := isMatching_insert hP hfu hc
        rw [xmul_bas, if_pos hM]
        have hnot : (u, c) ∉ P₀ := fun h => hc _ h (by simp [At])
        have ih := prodY_mem_spanGood U cs (insert (u, c) P₀) hM hnd' (by
          intro c' hc' e he
          rw [mem_insert] at he
          rcases he with rfl | he
          · simp only [At]; intro h; exact hcn (h ▸ hc')
          · exact hfree c' (List.mem_cons_of_mem _ hc') e he)
        refine Submodule.span_mono ?_ ih
        rintro _ ⟨Q, hQ, hsub, hcard, hy, rfl⟩
        refine ⟨Q, hQ, (subset_insert _ _).trans hsub, ?_, ?_, rfl⟩
        · rw [hcard, card_insert_of_notMem hnot]; simp; omega
        · intro y hyQ
          rw [mem_sdiff] at hyQ
          by_cases hyuc : y = (u, c)
          · subst hyuc; exact ⟨hu, by simp⟩
          · have := hy y (mem_sdiff.mpr ⟨hyQ.1, by simp [hyuc, hyQ.2]⟩)
            exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
      · rw [xmul_bas_row_used hfu hc, map_zero]; exact Submodule.zero_mem _

variable (K) in
/-- Matchings of size `j` and smaller weight than `P`. -/
def spanLow (P : Finset (E m n)) (j : ℕ) : Submodule K (Alg K m n) :=
  Submodule.span K {x | ∃ Q, IsMatching Q ∧ Q.card = j ∧ wt Q < wt P ∧ x = bas K Q}

/-- **Lemma E**: along a chain, `∏ Y · [P₀] = [P₀ ∪ chain] +` matchings of smaller weight. -/
theorem prodY_chain (U : Finset (Fin m)) :
    ∀ (as : List (E m n)) (P₀ : Finset (E m n)), IsMatching P₀ → IsChain as →
      (∀ x ∈ as, Free P₀ (.inl x.1) ∧ Free P₀ (.inr x.2)) → (∀ x ∈ as, x.1 ∈ U) →
      (∀ u ∈ U, Free P₀ (.inl u) → ∀ x ∈ as, u < x.1 → ∃ y ∈ as, y.1 = u) →
      prodY K U (as.map Prod.snd) (bas K P₀) - bas K (P₀ ∪ as.toFinset) ∈
        spanLow K (P₀ ∪ as.toFinset) (P₀.card + as.length)
  | [], P₀, _, _, _, _, _ => by simp [prodY]
  | (r, c) :: as, P₀, hP, hch, hfree, hU, hH => by
      unfold IsChain at hch
      rw [List.pairwise_cons] at hch
      obtain ⟨hhead, hch'⟩ := hch
      have hr : Free P₀ (.inl r) := (hfree (r, c) (by simp)).1
      have hc : Free P₀ (.inr c) := (hfree (r, c) (by simp)).2
      have hM := isMatching_insert hP hr hc
      have hnot : (r, c) ∉ P₀ := fun h => hc _ h (by simp [At])
      have hrU : r ∈ U := hU (r, c) (by simp)
      set P := P₀ ∪ ((r, c) :: as).toFinset with hPdef
      have hPeq : insert (r, c) P₀ ∪ as.toFinset = P := by
        rw [hPdef, List.toFinset_cons, union_insert, insert_union]
      have hcard : (insert (r, c) P₀).card + as.length = P₀.card + ((r, c) :: as).length := by
        rw [card_insert_of_notMem hnot]; simp; omega
      -- the induction hypothesis for the tail
      have ih := prodY_chain U as (insert (r, c) P₀) hM hch' (by
          intro x hx
          have hx' := hfree x (List.mem_cons_of_mem _ hx)
          have hrc := hhead x hx
          constructor
          · intro e he hat
            rw [mem_insert] at he
            rcases he with rfl | he
            · simp only [At] at hat; exact absurd hat (ne_of_lt hrc.1)
            · exact hx'.1 e he hat
          · intro e he hat
            rw [mem_insert] at he
            rcases he with rfl | he
            · simp only [At] at hat; exact absurd hat (ne_of_lt hrc.2)
            · exact hx'.2 e he hat)
        (fun x hx => hU x (List.mem_cons_of_mem _ hx)) (by
          intro u hu hfu x hx hux
          have hfu0 : Free P₀ (.inl u) := fun e he => hfu e (mem_insert_of_mem he)
          obtain ⟨y, hy, hyu⟩ := hH u hu hfu0 x (List.mem_cons_of_mem _ hx) hux
          rw [List.mem_cons] at hy
          rcases hy with hy | hy
          · rw [hy] at hyu
            exact absurd (show At (.inl u) ((r, c) : E m n) from hyu)
              (hfu (r, c) (mem_insert_self _ _))
          · exact ⟨y, hy, hyu⟩)
      rw [hPeq, hcard] at ih
      -- the edges of `P` dominate `(r, c)`
      have hdom : ∀ y ∈ ((r, c) :: as), r ≤ y.1 ∧ c ≤ y.2 := by
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨(hhead y hy).1.le, (hhead y hy).2.le⟩
      have hrow : ∀ u ∈ U, Free P₀ (.inl u) → r ≤ u := by
        intro u hu hfu
        by_contra hlt; push Not at hlt
        obtain ⟨y, hy, hyu⟩ := hH u hu hfu (r, c) (by simp) hlt
        have := (hdom y hy).1; rw [hyu] at this; exact absurd hlt (not_lt.mpr this)
      simp only [List.map_cons]
      rw [prodY_cons, ← add_sum_erase _ _ hrU, xmul_bas, if_pos hM]
      have hsplit : prodY K U (List.map Prod.snd as) (bas K (insert (r, c) P₀)) +
          ∑ u ∈ U.erase r, prodY K U (List.map Prod.snd as) (xmul K (u, c) (bas K P₀)) -
            bas K P = (prodY K U (List.map Prod.snd as) (bas K (insert (r, c) P₀)) -
              bas K P) + ∑ u ∈ U.erase r, prodY K U (List.map Prod.snd as)
                (xmul K (u, c) (bas K P₀)) := by abel
      rw [hsplit]
      refine Submodule.add_mem _ ih (Submodule.sum_mem _ fun u hu => ?_)
      rw [mem_erase] at hu
      by_cases hfu : Free P₀ (.inl u)
      · have hMu := isMatching_insert hP hfu hc
        rw [xmul_bas, if_pos hMu]
        have hnotu : (u, c) ∉ P₀ := fun h => hc _ h (by simp [At])
        have hsnd := (show IsChain as from hch').nodup_snd
        have hg := prodY_mem_spanGood (K := K) U (as.map Prod.snd) (insert (u, c) P₀) hMu hsnd (by
          intro c' hc' e he hat
          rw [List.mem_map] at hc'
          obtain ⟨x, hx, rfl⟩ := hc'
          rw [mem_insert] at he
          rcases he with rfl | he
          · simp only [At] at hat; exact absurd hat (ne_of_lt (hhead x hx).2)
          · exact (hfree x (List.mem_cons_of_mem _ hx)).2 e he hat)
        refine Submodule.span_mono ?_ hg
        rintro _ ⟨Q, hQ, hsub, hQcard, hy, rfl⟩
        refine ⟨Q, hQ, ?_, ?_, rfl⟩
        · rw [hQcard, card_insert_of_notMem hnotu]; simp; omega
        · have huc : (u, c) ∈ Q := hsub (mem_insert_self _ _)
          have hP0Q : P₀ ⊆ Q := (subset_insert _ _).trans hsub
          refine wt_lt (e := (r, c)) (by simp [hPdef]) ?_ ?_
          · intro hrcQ
            have := (hQ (u, c) huc (r, c) hrcQ).mpr rfl
            exact hu.1 this
          · intro x hx
            rw [mem_sdiff] at hx
            have hx0 : x ∉ P₀ := fun h => hx.2 (mem_union_left _ h)
            have hfx := (free_of_sdiff hQ hP0Q hx.1 hx0).1
            by_cases hxuc : x = (u, c)
            · subst hxuc
              have := hrow u hu.2 hfu
              have : r ≠ u := fun h => hu.1 h.symm
              have : r.val < u.val := lt_of_le_of_ne (hrow u hu.2 hfu) (fun h => this (Fin.ext h))
              simp only; omega
            · have hxs := hy x (mem_sdiff.mpr ⟨hx.1, by simp [hxuc, hx0]⟩)
              have h1 := hrow x.1 hxs.1 hfx
              rw [List.mem_map] at hxs
              obtain ⟨z, hz, hzx⟩ := hxs.2
              have h2 := (hhead z hz).2
              rw [hzx] at h2
              have : (r : ℕ) ≤ x.1 := h1
              have : (c : ℕ) < x.2 := h2
              simp only; omega
      · rw [xmul_bas_row_used hfu hc, map_zero]; exact Submodule.zero_mem _

/-! ## The row step (STRAIGHTENING-FP, Lemma 3) -/

lemma Free.mono {P P' : Finset (E m n)} (h : P ⊆ P') {w : Vtx m n} (hw : Free P' w) :
    Free P w := fun e he => hw e (h he)

/-- Free rows below `b` and used rows below `b` together number at most `b`. -/
lemma card_free_rows_le {P : Finset (E m n)} (hP : IsMatching P) (b : ℕ) :
    (univ.filter fun i : Fin m => i.val < b ∧ Free P (.inl i)).card +
      (P.filter fun x => x.1.val < b).card ≤ b := by
  set F := univ.filter fun i : Fin m => i.val < b ∧ Free P (.inl i)
  set G := (P.filter fun x => x.1.val < b).image Prod.fst
  have hG : G.card = (P.filter fun x => x.1.val < b).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_setOf_eq] at hx hy
    exact Prod.ext hxy ((hP x hx.1 y hy.1).mp hxy)
  have hdisj : Disjoint F G := by
    rw [disjoint_left]
    intro i hiF hiG
    simp only [F, mem_filter, mem_univ, true_and] at hiF
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hiG
    exact hiF.2 x (mem_filter.mp hx).1 (by simp [At])
  have hsub : F ∪ G ⊆ univ.filter fun i : Fin m => i.val < b := by
    intro i hi
    rw [mem_union] at hi
    rcases hi with hi | hi
    · simp only [F, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      simp only [mem_filter, mem_univ, true_and]; exact (mem_filter.mp hx).2
  have hb : (univ.filter fun i : Fin m => i.val < b).card ≤ b := by
    have : (univ.filter fun i : Fin m => i.val < b).card ≤ (range b).card := by
      apply card_le_card_of_injOn (fun i => i.val)
      · intro i hi; simpa using hi
      · intro x _ y _ h; exact Fin.ext h
    simpa using this
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hG] at this
  omega

/-- **Lemma 3 (row step)**: a matching failing a row prefix is, modulo `A_{j−1} + R_j`, a
combination of matchings of the same size and smaller weight. -/
theorem row_step {j : ℕ} {P : Finset (E m n)} (hP : IsMatching P) (hcard : P.card = j)
    (b : ℕ) (as : List (E m n)) (hch : IsChain as) (has : ∀ x ∈ as, x ∈ P ∧ x.1.val < b)
    (hfail : b < as.length + (P.filter fun x => x.1.val < b).card) :
    bas K P ∈ Nsub K j ⊔ spanLow K P j := by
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
  have hkill : prodY K U (as.map Prod.snd) (bas K P₀) ∈ Nsub K j := by
    refine prodY_mem_N j U (as.map Prod.snd) P₀ B hP₀m hch.nodup_snd ?_ ?_ ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact (hfreeA x hx).2
    · simp [hP₀card]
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
  have : bas K P = prodY K U (as.map Prod.snd) (bas K P₀) -
      (prodY K U (as.map Prod.snd) (bas K P₀) - bas K P) := by abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hkill) (Submodule.mem_sup_right hexp)

/-! ## Transposition -/

/-- Swap the two sides of the board. -/
def sw : E m n ↪ E n m := (Equiv.prodComm (Fin m) (Fin n)).toEmbedding

@[simp] lemma sw_apply (e : E m n) : sw e = (e.2, e.1) := rfl

lemma sw_sw (e : E m n) : sw (sw e) = e := rfl

lemma map_sw_map_sw (M : Finset (E m n)) : (M.map sw).map sw = M := by
  rw [map_map]
  have : (sw (m := m) (n := n)).trans sw = Function.Embedding.refl _ := by
    ext x <;> rfl
  rw [this, map_refl]

lemma isMatching_map_sw {M : Finset (E m n)} : IsMatching (M.map sw) ↔ IsMatching M := by
  constructor
  · intro h e he f hf
    have := h (sw e) (mem_map_of_mem _ he) (sw f) (mem_map_of_mem _ hf)
    simp only [sw_apply] at this; exact this.symm
  · intro h e he f hf
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    obtain ⟨f', hf', rfl⟩ := mem_map.mp hf
    have := h e' he' f' hf'
    simp only [sw_apply]; exact this.symm

lemma free_map_sw {M : Finset (E m n)} {w : Vtx m n} :
    Free (M.map sw) w.swap ↔ Free M w := by
  constructor
  · intro h e he hat
    refine h (sw e) (mem_map_of_mem _ he) ?_
    cases w <;> simpa [At] using hat
  · intro h e he hat
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    refine h e' he' ?_
    cases w <;> simpa [At] using hat

variable (K) in
/-- Transposition of the matching algebra. -/
def tr : Alg K m n →ₗ[K] Alg K n m := Finsupp.lmapDomain K K (fun M => M.map sw)

lemma tr_bas (M : Finset (E m n)) : tr K (bas K M) = bas K (M.map sw) := by
  simp [tr, bas]

lemma tr_xmul (e : E m n) (x : Alg K m n) : tr K (xmul K e x) = xmul K (sw e) (tr K x) := by
  have : (tr K).comp (xmul K e) = (xmul K (sw e)).comp (tr K (m := m) (n := n)) := by
    apply Finsupp.lhom_ext'
    intro M
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    change tr K (xmul K e (bas K M)) = xmul K (sw e) (tr K (bas K M))
    rw [tr_bas, xmul_bas, xmul_bas]
    have hins : (insert e M).map sw = insert (sw e) (M.map sw) := by
      rw [map_insert]
    rw [← hins, isMatching_map_sw]
    split_ifs <;> simp [tr_bas]
  exact LinearMap.congr_fun this x

lemma wt_map_sw (Q : Finset (E m n)) : wt (Q.map sw) = wt Q := by
  unfold wt
  rw [sum_map]
  refine sum_congr rfl fun x _ => ?_
  simp only [sw_apply]
  rw [Nat.mul_comm n m]
  congr 1; omega

lemma tr_A (t : ℕ) : Submodule.map (tr K) (A K (m := m) (n := n) t) ≤ A K t := by
  rw [A, Submodule.map_span_le]
  rintro _ ⟨M, hM, hc, rfl⟩
  rw [tr_bas]
  exact bas_mem_A (isMatching_map_sw.mpr hM) (by rw [card_map]; exact hc)

lemma tr_rho (M : Finset (E m n)) (w : Vtx m n) :
    tr K (rho K M w) = rho K (M.map sw) w.swap := by
  simp only [rho, map_sub, map_sum, tr_bas, tr_xmul]
  congr 1
  refine Finset.sum_nbij' (fun e => sw e) (fun e => sw e) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have h := (mem_filter.mp (mem_coe.mp he)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    cases w <;> exact h
  · intro e he
    have h := (mem_filter.mp (mem_coe.mp he)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    cases w <;> exact h
  · intro e _; rfl
  · intro e _; rfl
  · intro e _; rfl

lemma tr_R (t : ℕ) : Submodule.map (tr K) (R K (m := m) (n := n) t) ≤ R K t := by
  rw [R, Submodule.map_span_le]
  rintro _ ⟨M, w, hM, hc, hf, rfl⟩
  rw [tr_rho]
  exact Submodule.subset_span ⟨M.map sw, w.swap, isMatching_map_sw.mpr hM,
    by rw [card_map]; exact hc, free_map_sw.mpr hf, rfl⟩

lemma tr_Nsub (j : ℕ) : Submodule.map (tr K) (Nsub K (m := m) (n := n) j) ≤ Nsub K j := by
  rw [Nsub, Submodule.map_sup]
  exact sup_le_sup (tr_A _) (tr_R _)

lemma tr_spanLow (P : Finset (E m n)) (j : ℕ) :
    Submodule.map (tr K) (spanLow K P j) ≤ spanLow K (P.map sw) j := by
  rw [spanLow, Submodule.map_span_le]
  rintro _ ⟨Q, hQ, hc, hw, rfl⟩
  rw [tr_bas]
  exact Submodule.subset_span ⟨Q.map sw, isMatching_map_sw.mpr hQ, by rw [card_map]; exact hc,
    by rw [wt_map_sw, wt_map_sw]; exact hw, rfl⟩

/-- **The column step**, by transposition. -/
theorem col_step {j : ℕ} {P : Finset (E m n)} (hP : IsMatching P) (hcard : P.card = j)
    (b : ℕ) (as : List (E m n)) (hch : IsChain as) (has : ∀ x ∈ as, x ∈ P ∧ x.2.val < b)
    (hfail : b < as.length + (P.filter fun x => x.2.val < b).card) :
    bas K P ∈ Nsub K j ⊔ spanLow K P j := by
  have hchT : IsChain (as.map sw) := by
    unfold IsChain at hch ⊢
    rw [List.pairwise_map]
    exact hch.imp fun h => ⟨h.2, h.1⟩
  have hfilt : ((P.map sw).filter fun x => x.1.val < b).card =
      (P.filter fun x => x.2.val < b).card := by
    rw [filter_map, card_map]; rfl
  have hT := row_step (K := K) (isMatching_map_sw.mpr hP) (by rw [card_map, hcard]) b
    (as.map sw) hchT (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨mem_map_of_mem _ (has y hy).1, (has y hy).2⟩)
    (by rw [List.length_map, hfilt]; exact hfail)
  have hmap := Submodule.mem_map_of_mem (f := tr K) hT
  rw [tr_bas, map_sw_map_sw, Submodule.map_sup] at hmap
  have := sup_le_sup (tr_Nsub (K := K) (m := n) (n := m) j) (tr_spanLow (K := K) (P.map sw) j)
  rw [map_sw_map_sw] at this
  exact this hmap

/-! ## Terminal matchings span (STRAIGHTENING-FP, Theorem 4) -/

variable (K) in
/-- The span of the terminal `j`-matchings. -/
def spanTerm (j : ℕ) : Submodule K (Alg K m n) :=
  Submodule.span K {x | ∃ T, IsMatching T ∧ T.card = j ∧ Terminal T ∧ x = bas K T}

/-- **Theorem 4.** Every `j`-matching lies in `A_{j−1} + R_j + span(terminal j-matchings)`. -/
theorem bas_mem_span_terminal {j : ℕ} :
    ∀ (w : ℕ) (P : Finset (E m n)), wt P = w → IsMatching P → P.card = j →
      bas K P ∈ Nsub K j ⊔ spanTerm K j := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro P hw hP hcard
    by_cases hT : Terminal P
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨P, hP, hcard, hT, rfl⟩)
    · have hlow : bas K P ∈ Nsub K j ⊔ spanLow K P j := by
        unfold Terminal at hT
        rw [not_and_or] at hT
        rcases hT with hT | hT
        · push Not at hT
          obtain ⟨b, as, hch, has, hfail⟩ := hT
          exact row_step hP hcard b as hch has hfail
        · push Not at hT
          obtain ⟨b, as, hch, has, hfail⟩ := hT
          exact col_step hP hcard b as hch has hfail
      have hle : spanLow K P j ≤ Nsub K j ⊔ spanTerm K j := by
        rw [spanLow, Submodule.span_le]
        rintro _ ⟨Q, hQ, hQc, hQw, rfl⟩
        exact ih (wt Q) (hw ▸ hQw) Q rfl hQ hQc
      exact (sup_le le_sup_left hle) hlow

end TheoremP.Matching

namespace TheoremP
open Matching Module

/-- The terminal `j`-matchings of the `m × n` board. -/
def termSet (m n j : ℕ) : Finset (Finset (E m n)) :=
  (univ : Finset (Finset (E m n))).filter fun T => IsMatching T ∧ T.card = j ∧ Terminal T

/-- **Layers are bounded by the number of terminal matchings** (Lemma 1 + Theorem 4). -/
theorem layerDim_le_card_termSet (p m n j t : ℕ) [Fact p.Prime] (hj : 1 ≤ j) (hjt : j ≤ t) :
    layerDim p m n j t ≤ (termSet m n j).card := by
  unfold layerDim
  rw [if_neg (by omega)]
  set X := A (ZMod p) (m := m) (n := n) (j - 1) ⊔ R (ZMod p) t with hX
  set S := spanTerm (ZMod p) (m := m) (n := n) j with hS
  have hSeq : S = Submodule.span (ZMod p) ↑((termSet m n j).image (bas (ZMod p))) := by
    rw [hS, spanTerm]
    congr 1
    ext x
    simp only [termSet, coe_image, coe_filter, mem_univ, true_and, Set.mem_image,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨T, h1, h2, h3, rfl⟩; exact ⟨T, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨T, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨T, h1, h2, h3, rfl⟩
  have hSrank : finrank (ZMod p) S ≤ (termSet m n j).card := by
    rw [hSeq]
    exact (finrank_span_finset_le_card (R := ZMod p) _).trans card_image_le
  have hle : A (ZMod p) (m := m) (n := n) j ⊔ R (ZMod p) t ≤ X ⊔ S := by
    refine sup_le ?_ (le_sup_left.trans' (le_sup_right))
    rw [A, Submodule.span_le]
    rintro _ ⟨M, hM, hc, rfl⟩
    by_cases hcj : M.card ≤ j - 1
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (bas_mem_A hM hcj))
    · have hcard : M.card = j := by omega
      have := bas_mem_span_terminal (K := ZMod p) (wt M) M rfl hM hcard
      have hN : Nsub (ZMod p) (m := m) (n := n) j ≤ X :=
        sup_le_sup le_rfl (R_mono hjt)
      exact (sup_le_sup_right hN S) this
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X S
  omega

end TheoremP

/-! ## Counting: at most `h_j` terminal matchings

Schensted insertion of the columns, in row order, sends a terminal `j`-matching of the
`(n+B) × n` board to a pair of lattice words (`StdPairs.StdPair n B j`): the recording
letters of the rows, and the row indices of the columns in the final tableau.  The lattice
condition on letter `0` is terminality, via the first-row chains `RSK.row0_chain_lt`; the
other letters are column strictness.  The map is injective by `RSK.eq_of_rowIdx` and
`RSK.eq_of_st_rec`, and `StdPairs.card_stdPair` counts the pairs: `h n B j`.
-/

namespace TheoremP.TermCount
open Matching RSK Words

variable {m n : ℕ}

/-- The column matched to row `k`, if any. -/
def colAt (P : Finset (E m n)) (k : ℕ) : Option ℕ :=
  if h : ∃ e ∈ P, e.1.val = k then some h.choose.2.val else none

variable {P : Finset (E m n)}

lemma colAt_some_iff (hP : IsMatching P) {k c : ℕ} :
    colAt P k = some c ↔ ∃ e ∈ P, e.1.val = k ∧ e.2.val = c := by
  unfold colAt
  split_ifs with h
  · have hs := h.choose_spec
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨_, hs.1, hs.2, rfl⟩
    · rintro ⟨e, he, h1, rfl⟩
      have : h.choose.1 = e.1 := Fin.ext (hs.2.trans h1.symm)
      exact congrArg Fin.val ((hP _ hs.1 _ he).mp this)
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨e, he, h1, _⟩; exact h ⟨e, he, h1⟩

lemma colAt_none_iff {k : ℕ} : colAt P k = none ↔ ∀ e ∈ P, e.1.val ≠ k := by
  unfold colAt
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]
    obtain ⟨e, he, h1⟩ := h
    exact fun H => H e he h1
  · simp only [true_iff]
    exact fun e he h1 => h ⟨e, he, h1⟩

lemma mem_iff_colAt (hP : IsMatching P) (e : E m n) :
    e ∈ P ↔ colAt P e.1.val = some e.2.val := by
  rw [colAt_some_iff hP (k := e.1.val) (c := e.2.val)]
  constructor
  · intro he; exact ⟨e, he, rfl, rfl⟩
  · rintro ⟨e', he', h1, h2⟩
    have : e' = e := Prod.ext (Fin.ext h1) (Fin.ext h2)
    rwa [← this]

lemma winj (hP : IsMatching P) : WInj (colAt P) := by
  intro i i' c h h'
  obtain ⟨e, he, h1, h2⟩ := (colAt_some_iff hP).mp h
  obtain ⟨e', he', h1', h2'⟩ := (colAt_some_iff hP).mp h'
  have : e.1 = e'.1 := (hP _ he _ he').mpr (Fin.ext (h2.trans h2'.symm))
  rw [← h1, ← h1', this]

lemma colAt_lt (hP : IsMatching P) {k c : ℕ} (h : colAt P k = some c) : c < n ∧ k < m := by
  obtain ⟨e, _, h1, h2⟩ := (colAt_some_iff hP).mp h
  exact ⟨h2 ▸ e.2.2, h1 ▸ e.1.2⟩

lemma colAt_ge {k : ℕ} (hk : m ≤ k) : colAt P k = none :=
  colAt_none_iff.mpr fun e _ h => by have := e.1.2; omega

lemma ent_lt (hP : IsMatching P) {k c : ℕ} (h : c ∈ ent (st (colAt P) k)) : c < n := by
  obtain ⟨i, _, hi⟩ := (mem_ent_st k c).mp h
  exact (colAt_lt hP hi).1

lemma card_ent_le (hP : IsMatching P) (k : ℕ) : (ent (st (colAt P) k)).card ≤ n := by
  calc _ ≤ (range n).card := card_le_card fun c hc => mem_range.mpr (ent_lt hP hc)
    _ = n := card_range n

lemma mem_ent_final (hP : IsMatching P) (c : ℕ) :
    c ∈ ent (st (colAt P) m) ↔ ∃ e ∈ P, e.2.val = c := by
  rw [mem_ent_st]
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨e, he, _, h2⟩ := (colAt_some_iff hP).mp hi
    exact ⟨e, he, h2⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.1, e.1.2, (mem_iff_colAt hP e).mp he⟩

lemma rec_le (hP : IsMatching P) (k : ℕ) : rec (colAt P) k ≤ n := by
  rcases hk : colAt P k with _ | c
  · rw [rec_none hk]; omega
  · rw [rec_some hk]
    have hT := tab_st (winj hP) k
    have hc := not_mem_ent_st (winj hP) hk
    have h1 := ins_snd_lt _ _ hT hc
    have h2 := length_le_card_ent _ (ins_tab _ _ hT hc).1
    have h3 := card_ent_le hP (k + 1)
    rw [st_some hk] at h3
    omega

lemma rowIdx_final_le (hP : IsMatching P) (y : ℕ) : rowIdx (st (colAt P) m) y ≤ n :=
  (rowIdx_le _ _).trans ((length_le_card_ent _ (tab_st (winj hP) m)).trans (card_ent_le hP m))

/-! ### Counting helpers -/

lemma cnt_val {M : ℕ} (g : ℕ → ℕ) (ρ a : ℕ) :
    cnt (fun x : Fin M => g x.val) ρ a = ((range M).filter fun i => i < a ∧ g i = ρ).card := by
  unfold cnt
  rw [← card_map Fin.valEmbedding]
  congr 1; ext z
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨hz, hx⟩; exact ⟨⟨z, hz⟩, hx, rfl⟩

/-- Used rows below `b` are the edges below `b`. -/
lemma card_rows_lt (hP : IsMatching P) (b : ℕ) (_hb : b ≤ m) :
    ((range b).filter fun i => colAt P i = none).card + (P.filter fun e => e.1.val < b).card
      = b := by
  have : (P.filter fun e => e.1.val < b).card =
      ((range b).filter fun i => ¬ colAt P i = none).card := by
    rw [← card_image_of_injOn (f := fun e : E m n => e.1.val)]
    · congr 1; ext i
      simp only [mem_image, mem_filter, mem_range, colAt_none_iff, not_forall, not_not]
      constructor
      · rintro ⟨e, ⟨he, hb⟩, rfl⟩; exact ⟨hb, e, he, rfl⟩
      · rintro ⟨hi, e, he, rfl⟩; exact ⟨e, ⟨he, hi⟩, rfl⟩
    · intro e he e' he' h
      simp only [coe_filter, Set.mem_setOf_eq] at he he'
      have h1 : e.1 = e'.1 := Fin.ext h
      exact Prod.ext h1 ((hP _ he.1 _ he'.1).mp h1)
  rw [this, card_filter_add_card_filter_not, card_range]

lemma card_cols_lt (hP : IsMatching P) (b : ℕ) (_hb : b ≤ n) :
    ((range b).filter fun i => i ∉ ent (st (colAt P) m)).card +
      (P.filter fun e => e.2.val < b).card = b := by
  have : (P.filter fun e => e.2.val < b).card =
      ((range b).filter fun i => ¬ i ∉ ent (st (colAt P) m)).card := by
    rw [← card_image_of_injOn (f := fun e : E m n => e.2.val)]
    · congr 1; ext i
      simp only [mem_image, mem_filter, mem_range, not_not, mem_ent_final hP]
      constructor
      · rintro ⟨e, ⟨he, hb⟩, rfl⟩; exact ⟨hb, e, he, rfl⟩
      · rintro ⟨hi, e, he, rfl⟩; exact ⟨e, ⟨he, hi⟩, rfl⟩
    · intro e he e' he' h
      simp only [coe_filter, Set.mem_setOf_eq] at he he'
      have h2 : e.2 = e'.2 := Fin.ext h
      exact Prod.ext ((hP _ he.1 _ he'.1).mpr h2) h2
  rw [this, card_filter_add_card_filter_not, card_range]

/-- A chain of positions becomes a chain of edges. -/
lemma lift_chain (hP : IsMatching P) : ∀ as : List (ℕ × ℕ),
    (∀ x ∈ as, colAt P x.1 = some x.2) →
    ∃ es : List (E m n), es.map (fun e => (e.1.val, e.2.val)) = as ∧ ∀ e ∈ es, e ∈ P
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: as, h => by
    obtain ⟨es, h1, h2⟩ := lift_chain hP as fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨e, he, he1, he2⟩ := (colAt_some_iff hP).mp (h x (by simp))
    refine ⟨e :: es, by simp [h1, he1, he2], ?_⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact he
    · exact h2 e' he'

lemma chain_bound (hP : IsMatching P) (as : List (ℕ × ℕ))
    (hp : as.Pairwise (fun x z => x.1 < z.1 ∧ x.2 < z.2))
    (hm : ∀ x ∈ as, colAt P x.1 = some x.2) :
    ∃ es : List (E m n), IsChain es ∧ es.length = as.length ∧ ∀ e ∈ es, e ∈ P ∧
      (e.1.val, e.2.val) ∈ as := by
  obtain ⟨es, h1, h2⟩ := lift_chain hP as hm
  refine ⟨es, ?_, by rw [← h1, List.length_map], fun e he => ⟨h2 e he, ?_⟩⟩
  · rw [← h1] at hp
    exact (List.pairwise_map.mp hp).imp fun h => h
  · rw [← h1]; exact List.mem_map_of_mem he

lemma getD_subset_ent (T : List (Finset ℕ)) (i : ℕ) : T.getD i ∅ ⊆ ent T := by
  intro z hz
  rw [mem_ent]
  by_cases hl : i < T.length
  · refine ⟨_, ?_, hz⟩; rw [List.getD_eq_getElem T ∅ hl]; exact List.getElem_mem hl
  · rw [List.getD_eq_default T ∅ (by omega)] at hz; simp at hz

lemma strict_card_lt {r s : Finset ℕ} (h : Strict r s) (a : ℕ) :
    (s.filter (· < a)).card ≤ (r.filter (· < a)).card := by
  cases a with
  | zero => simp
  | succ a =>
    have e : s.filter (· < a + 1) = s.filter (· ≤ a) := by
      ext z; simp only [mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [e]
    exact (h a).trans (card_le_card fun z hz => by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)

/-! ### The two words -/

section Words
variable {n B : ℕ} {P : Finset (E (n + B) n)}

lemma cntA_succ (hP : IsMatching P) (ρ a : ℕ) :
    cnt (fun x : Fin (n + B) => rec (colAt P) x.val) (ρ + 1) a = len (st (colAt P) a) ρ := by
  rw [cnt_val, len_st (winj hP)]
  congr 1; ext i; simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; refine ⟨?_, h1, h2⟩
    by_contra hi; rw [rec_none (colAt_ge (by omega))] at h2; omega

lemma cntA_zero (a : ℕ) :
    cnt (fun x : Fin (n + B) => rec (colAt P) x.val) 0 a =
      ((range (min a (n + B))).filter fun i => colAt P i = none).card := by
  rw [cnt_val]; congr 1; ext i
  simp only [mem_filter, mem_range, rec_eq_zero, lt_min_iff]
  tauto

lemma latA (hP : IsMatching P) (hT : Terminal P) :
    Lattice (fun x : Fin (n + B) => rec (colAt P) x.val) := by
  intro ρ a
  cases ρ with
  | zero =>
    rw [cntA_succ hP, cntA_zero]
    set b := min a (n + B)
    obtain ⟨as, hp, hm, hlen⟩ := row0_chain_lt (winj hP) a n
    have e : ((st (colAt P) a).getD 0 ∅).filter (· < n) = (st (colAt P) a).getD 0 ∅ :=
      filter_true_of_mem fun z hz => ent_lt hP (getD_subset_ent _ _ hz)
    rw [e] at hlen
    obtain ⟨es, hes, hl, hmem⟩ := chain_bound hP as hp (fun x hx => (hm x hx).1)
    have h1 := hT.1 b es hes (fun e he => ⟨(hmem e he).1, by
      have h3 : e.1.val < a := (hm _ (hmem e he).2).2.1
      have h4 := e.1.isLt; omega⟩)
    have h2 := card_rows_lt hP b (min_le_right _ _)
    unfold len; omega
  | succ ρ =>
    rw [cntA_succ hP, cntA_succ hP]
    exact strict_card_le (strict_getD _ (tab_st (winj hP) a) ρ)

lemma cntC_succ (hP : IsMatching P) (ρ a : ℕ) :
    cnt (fun y : Fin n => rowIdx (st (colAt P) (n + B)) y.val) (ρ + 1) a =
      (((st (colAt P) (n + B)).getD ρ ∅).filter (· < a)).card := by
  rw [cnt_val]; congr 1; ext i
  simp only [mem_filter, mem_range, rowIdx_eq_succ _ (tab_st (winj hP) _)]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨ent_lt hP (getD_subset_ent _ _ h2), h1, h2⟩

lemma cntC_zero (a : ℕ) :
    cnt (fun y : Fin n => rowIdx (st (colAt P) (n + B)) y.val) 0 a =
      ((range (min a n)).filter fun i => i ∉ ent (st (colAt P) (n + B))).card := by
  rw [cnt_val]; congr 1; ext i
  simp only [mem_filter, mem_range, rowIdx_eq_zero, lt_min_iff]
  tauto

lemma latC (hP : IsMatching P) (hT : Terminal P) :
    Lattice (fun y : Fin n => rowIdx (st (colAt P) (n + B)) y.val) := by
  intro ρ a
  cases ρ with
  | zero =>
    rw [cntC_succ hP, cntC_zero]
    set b := min a n
    obtain ⟨as, hp, hm, hlen⟩ := row0_chain_lt (winj hP) (n + B) b
    have e : ((st (colAt P) (n + B)).getD 0 ∅).filter (· < b) =
        ((st (colAt P) (n + B)).getD 0 ∅).filter (· < a) := by
      apply filter_congr; intro z hz
      have := ent_lt hP (getD_subset_ent _ _ hz); simp only [b, lt_min_iff]; tauto
    rw [e] at hlen
    obtain ⟨es, hes, hl, hmem⟩ := chain_bound hP as hp (fun x hx => (hm x hx).1)
    have h1 := hT.2 b es hes (fun e he => ⟨(hmem e he).1, (hm _ (hmem e he).2).2.2⟩)
    have h2 := card_cols_lt hP b (min_le_right _ _)
    omega
  | succ ρ =>
    rw [cntC_succ hP, cntC_succ hP]
    exact strict_card_lt (strict_getD _ (tab_st (winj hP) _) ρ) a

lemma card_le_n (hP : IsMatching P) : P.card ≤ n := by
  have := card_cols_lt hP n le_rfl
  rw [filter_true_of_mem (s := P) (p := fun e : E (n + B) n => e.2.val < n)
      fun e _ => e.2.isLt] at this; omega

lemma stdPair_of_term (hP : IsMatching P) (hT : Terminal P) :
    StdPairs.IsStdPair n B P.card (fun x : Fin (n + B) => rec (colAt P) x.val)
      (fun y : Fin n => rowIdx (st (colAt P) (n + B)) y.val) := by
  have hj := card_le_n hP
  refine ⟨hj, latA hP hT, latC hP hT, fun ρ hρ => ?_, ?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hρ
    rw [← cnt_N, ← cnt_N, cntA_succ hP, cntC_succ hP,
      filter_true_of_mem fun z hz => ent_lt hP (getD_subset_ent _ _ hz)]
    rfl
  · rw [← cnt_N, cntC_zero, min_self]
    have := card_cols_lt hP n le_rfl
    rw [filter_true_of_mem (s := P) (p := fun e : E (n + B) n => e.2.val < n)
      fun e _ => e.2.isLt] at this; omega
  · rw [← cnt_N, cntA_zero, min_self]
    have := card_rows_lt hP (n + B) le_rfl
    rw [filter_true_of_mem (s := P) (p := fun e : E (n + B) n => e.1.val < n + B)
      fun e _ => e.1.isLt] at this; omega

/-- The pair of words of a matching, as a pair of `Fin (n+1)`-valued words. -/
def toPair (P : Finset (E (n + B) n)) : (Fin (n + B) → Fin (n + 1)) × (Fin n → Fin (n + 1)) :=
  (fun x => ⟨min (rec (colAt P) x.val) n, by omega⟩,
    fun y => ⟨min (rowIdx (st (colAt P) (n + B)) y.val) n, by omega⟩)

lemma toPair_fst (hP : IsMatching P) (x : Fin (n + B)) :
    ((toPair P).1 x : ℕ) = rec (colAt P) x.val := by
  exact min_eq_left (rec_le hP _)

lemma toPair_snd (hP : IsMatching P) (y : Fin n) :
    ((toPair P).2 y : ℕ) = rowIdx (st (colAt P) (n + B)) y.val := by
  exact min_eq_left (rowIdx_final_le hP _)

lemma toPair_inj {P P' : Finset (E (n + B) n)} (hP : IsMatching P) (hP' : IsMatching P')
    (h : toPair P = toPair P') : P = P' := by
  have hT : st (colAt P) (n + B) = st (colAt P') (n + B) := by
    apply eq_of_rowIdx (tab_st (winj hP) _) (tab_st (winj hP') _)
    intro z
    by_cases hz : z < n
    · have : ((toPair P).2 ⟨z, hz⟩ : ℕ) = ((toPair P').2 ⟨z, hz⟩ : ℕ) := by rw [h]
      rwa [toPair_snd hP, toPair_snd hP'] at this
    · rw [(rowIdx_eq_zero _ _).mpr fun hm => hz (ent_lt hP hm),
        (rowIdx_eq_zero _ _).mpr fun hm => hz (ent_lt hP' hm)]
  have hr : ∀ i < n + B, rec (colAt P) i = rec (colAt P') i := by
    intro i hi
    have : ((toPair P).1 ⟨i, hi⟩ : ℕ) = ((toPair P').1 ⟨i, hi⟩ : ℕ) := by rw [h]
    rwa [toPair_fst hP, toPair_fst hP'] at this
  have hc := eq_of_st_rec (winj hP) (winj hP') (n + B) hT hr
  ext e
  rw [mem_iff_colAt hP, mem_iff_colAt hP', hc _ e.1.2]

end Words

/-- **At most `h_j` terminal `j`-matchings** (the half of STRAIGHTENING-FP Proposition 5 that
Theorem P needs), by Schensted insertion into pairs of lattice words. -/
theorem card_termSet_le (n B j : ℕ) : (termSet (n + B) n j).card ≤ h n B j := by
  let t := (univ : Finset ((Fin (n + B) → Fin (n + 1)) × (Fin n → Fin (n + 1)))).filter
    fun v => StdPairs.IsStdPair n B j (fun x => (v.1 x : ℕ)) (fun y => (v.2 y : ℕ))
  have h1 : (termSet (n + B) n j).card ≤ t.card := by
    apply card_le_card_of_injOn toPair
    · intro P hP
      simp only [termSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP
      simp only [t, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      obtain ⟨hm, hc, hT⟩ := hP
      have := stdPair_of_term (B := B) hm hT
      rw [hc] at this
      convert this using 2
      · exact toPair_fst hm _
      · exact toPair_snd hm _
    · intro P hP P' hP' h
      simp only [termSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP hP'
      exact toPair_inj hP.1 hP'.1 h
  by_cases hjn : j ≤ n
  · have h2 : t.card = h n B j := by
      rw [← StdPairs.card_stdPair B hjn, ← Fintype.card_subtype]; rfl
    omega
  · have h2 : t = ∅ := by
      apply filter_false_of_mem; intro v _ hv; exact hjn hv.1
    rw [h2, card_empty] at h1; omega

/-- The empty matching is terminal, so `h n B 0 ≥ 1`. -/
lemma one_le_card_termSet_zero (m n : ℕ) : 1 ≤ (termSet m n 0).card := by
  apply card_pos.mpr
  refine ⟨∅, ?_⟩
  have hT : Terminal (∅ : Finset (E m n)) := by
    constructor <;>
    · intro b as _ has
      cases as with
      | nil => simp
      | cons x _ => exact absurd (has x (by simp)).1 (by simp)
  exact mem_filter.mpr ⟨mem_univ _, fun e he => by simp at he, card_empty, hT⟩

/-- The `j = 0` layer has dimension at most one. -/
lemma layerDim_zero_le (p m n t : ℕ) [Fact p.Prime] : layerDim p m n 0 t ≤ 1 := by
  unfold layerDim
  rw [if_pos rfl]
  set X := A (ZMod p) (m := m) (n := n) 0
  set Y := R (ZMod p) (m := m) (n := n) t
  have hX : X ≤ Submodule.span (ZMod p) ({bas (ZMod p) (∅ : Finset (E m n))} : Set _) := by
    rw [show X = A (ZMod p) 0 from rfl, A, Submodule.span_le]
    rintro _ ⟨M, _, hc, rfl⟩
    rw [card_eq_zero.mp (Nat.le_zero.mp hc)]
    exact Submodule.subset_span rfl
  have h1 := (Submodule.finrank_mono hX).trans (finrank_span_le_card _)
  simp only [Set.toFinset_singleton, card_singleton] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

end TheoremP.TermCount

namespace TheoremP

/-- **The cited input `Straightening` holds** (for `B = p^a`, as stated in `Cited.lean`). -/
theorem straightening_holds : Straightening := by
  intro p _ n a j t _ hjt _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (TermCount.layerDim_zero_le p _ n t).trans
      ((TermCount.one_le_card_termSet_zero _ _).trans (TermCount.card_termSet_le n _ 0))
  · exact (layerDim_le_card_termSet p _ n j t hj hjt).trans (TermCount.card_termSet_le n _ j)

end TheoremP

