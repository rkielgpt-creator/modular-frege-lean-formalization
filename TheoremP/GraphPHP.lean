module

public import TheoremP.TheoremE

@[expose] public section

/-!
# Lemma S (chains) and Theorem GP: pigeonhole on a degree-3 graph
(notes `lines/L5-ac0p-frege/GRAPH-PHP.md` §§1–3)

* `GFPHP G`, `GPHP G`: (functional) pigeonhole on a bipartite graph `G ⊆ P × H`, written over
  the variables `P × H` (only edge variables occur in the clauses).
* `gEdge n`: the chain graph `G_n` of GRAPH-PHP.md §1, with pigeons `p_{i,k}` (`.inl (i, k)`)
  and fillers `r_{a,k}` (`.inr (a, k)`), holes `g_{i,j}` (`.inl (i, j)`) and `e_{i,a}`
  (`.inr (i, a)`).  Indices start at `0`, and `g_{i,n−1}` is an extra isolated hole (it has no
  edges, so it occurs in no clause).  Maximum degree 3.
* **Lemma S** (`FEval.chain`): the chain substitution of GRAPH-PHP.md §2 turns an evaluation
  of functional pigeonhole on the complete board `Fin (n+1) × Fin n` into a Definition W
  evaluation of `GFPHP (gEdge n)` through the same degree.  It is Corollary C2
  (`WEval.pullbackSum`): every edge variable goes to a sum of exclusive board variables, or
  to `1 −` such a sum.
* **Theorem GP, end to end** (`theoremGP`): from Theorem P's evaluation.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

variable {p : ℕ} [Fact p.Prime]

/-! ### Pigeonhole on a bipartite graph -/

section Graph
variable {P H : Type} [Fintype H]

/-- Pigeonhole (pigeon and collision clauses) on the bipartite graph `G`. -/
def GPHP (G : P → H → Prop) : CNF (P × H) :=
  {C | ∃ i, C = posClause ((univ.filter (G i)).image fun a => (i, a))} ∪
  {C | ∃ i i' a, i ≠ i' ∧ G i a ∧ G i' a ∧ C = negPairT (i, a) (i', a)}

/-- Functional pigeonhole on the bipartite graph `G`. -/
def GFPHP (G : P → H → Prop) : CNF (P × H) :=
  GPHP G ∪ {C | ∃ i a a', a ≠ a' ∧ G i a ∧ G i a' ∧ C = negPairT (i, a) (i, a')}

lemma negPairT_card (x y : P × H) : (negPairT x y).card ≤ 3 :=
  (card_insert_le _ _).trans (by simp)

lemma sum_posClause_image {R : Type} [AddCommMonoid R] (G : P → H → Prop) (i : P)
    (f : P × H → R) :
    ∑ x ∈ (univ.filter (G i)).image (fun a => (i, a)), f x = ∑ a ∈ univ.filter (G i), f (i, a) :=
  sum_image (fun a _ b _ h => by simpa using h)

lemma posClause_card_le (G : P → H → Prop) (i : P) :
    (posClause ((univ.filter (G i)).image fun a => (i, a))).card ≤ (univ.filter (G i)).card := by
  unfold posClause
  calc _ ≤ ((univ.filter (G i)).image fun a => (i, a)).card := by convert card_image_le
    _ ≤ _ := by convert card_image_le

lemma GPHP_subset (G : P → H → Prop) : GPHP G ⊆ GFPHP G := Set.subset_union_left

end Graph

/-- A Definition W evaluation of `F` evaluates every sub-CNF. -/
def WEval.mono {σ : Type} {F F' : CNF σ} {D : ℕ} (E : WEval p F D) (h : F' ⊆ F) :
    WEval p F' D where
  V := E.V
  U := E.U
  A := E.A
  nonzero := E.nonzero
  dim := E.dim
  sat := fun C hC => E.sat C (h hC)

/-! ### Products of routes -/

section Routes
variable {P H : Type} [Fintype H] {D : ℕ} (E : FEval p P H D)

/-- Two distinct variables that share a pigeon or a hole are exclusive. -/
lemma FEval.killed_pair {x x' : P × H} (hne : x ≠ x') (hs : x.1 = x'.1 ∨ x.2 = x'.2) :
    Killed E.A (X x * X x') := by
  obtain ⟨i, a⟩ := x
  obtain ⟨i', a'⟩ := x'
  by_cases h1 : i = i'
  · subst h1
    exact E.func i a a' (fun h => hne (by rw [h]))
  · have h2 : a = a' := hs.resolve_left h1
    subst h2
    exact E.coll i i' a h1

/-- `(∑_S x)(∑_T x)` is killed when every pair across is exclusive. -/
lemma FEval.killed_sum_mul_sum {S T : Finset (P × H)}
    (h : ∀ x ∈ S, ∀ x' ∈ T, x ≠ x' ∧ (x.1 = x'.1 ∨ x.2 = x'.2)) :
    Killed E.A ((∑ x ∈ S, X x) * ∑ x ∈ T, X x) := by
  rw [sum_mul_sum]
  exact Killed.sum _ fun x hx => Killed.sum _ fun x' hx' =>
    E.killed_pair (h x hx x' hx').1 (h x hx x' hx').2

/-- `(∑_S x)(1 − ∑_T x)` is killed when `S ⊆ T` and the variables of `T` are exclusive. -/
lemma FEval.killed_sum_mul_neg (hD : 2 ≤ D) {S T : Finset (P × H)} (hST : S ⊆ T)
    (hT : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → x.1 = x'.1 ∨ x.2 = x'.2) :
    Killed E.A ((∑ x ∈ S, X x) * (1 - ∑ x ∈ T, X x)) := by
  rw [mul_sub, mul_one, sum_mul, ← sum_sub_distrib]
  refine Killed.sum _ fun x hx => ?_
  have hxT := hST hx
  rw [← add_sum_erase T _ hxT, mul_add,
    show (X x : MvPolynomial (P × H) (ZMod p)) - (X x * X x + X x * ∑ x' ∈ T.erase x, X x') =
      (X x - X x * X x) + (-1 : ZMod p) • (X x * ∑ x' ∈ T.erase x, X x') by
      rw [neg_one_smul]; ring]
  refine Killed.add ?_ (Killed.smul ?_ _)
  · have := RKill.of_cube (A := E.A) (e := 2) (g := X x - X x * X x)
      ((totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X])
        ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))))
      (fun y hy => by simp [hy x]) 1 (by simp; omega)
    rwa [one_mul] at this
  · rw [mul_sum]
    refine Killed.sum _ fun x' hx' => ?_
    have hne : x' ≠ x := ne_of_mem_erase hx'
    exact E.killed_pair (Ne.symm hne) (hT x hxT x' (mem_of_mem_erase hx') (Ne.symm hne))

end Routes

/-! ### The chain graph `G_n` and the chain substitution -/

section Chain
variable (n : ℕ)

/-- Pigeons of `G_n`: `p_{i,k}` and the fillers `r_{a,k}`. -/
abbrev GPig := Fin (n + 1) × Fin n ⊕ Fin n × Fin n
/-- Holes of `G_n`: `g_{i,j}` (`j = n − 1` isolated) and `e_{i,a}`. -/
abbrev GHole := Fin (n + 1) × Fin n ⊕ Fin (n + 1) × Fin n
/-- The variables of the complete board. -/
abbrev Board := Fin (n + 1) × Fin n

/-- The edges of `G_n` (GRAPH-PHP.md §1, indices from `0`). -/
def gEdge : GPig n → GHole n → Prop
  | .inl (i, k), .inr (i', a) => i' = i ∧ a = k
  | .inl (i, k), .inl (i', j) => i' = i ∧ (j = k ∧ k.val + 1 < n ∨ j.val + 1 = k.val)
  | .inr (a, k), .inr (i, a') => a' = a ∧ (i.val = k.val ∨ i.val = k.val + 1)
  | .inr _, .inl _ => False

/-- The route of an edge variable: the board variables it sums. -/
def cR : GPig n × GHole n → Board n → Prop
  | (.inl (i, k), .inr (i', a)), x => i' = i ∧ a = k ∧ x = (i, k)
  | (.inl (i, k), .inl (i', j)), x =>
      i' = i ∧ x.1 = i ∧ (j = k ∧ k < x.2 ∨ j.val + 1 = k.val ∧ x.2 < k)
  | (.inr (a, k), .inr (i, a')), x =>
      a' = a ∧ (i.val = k.val ∨ i.val = k.val + 1) ∧ x.2 = a ∧ k.val < x.1.val
  | (.inr _, .inl _), _ => False

/-- The edge variables that go to `1 −` their route. -/
def cNeg : GPig n × GHole n → Prop
  | (.inr (a, k), .inr (i, a')) => a' = a ∧ i.val = k.val + 1
  | (.inl _, _) => False
  | (.inr _, .inl _) => False

omit [Fact p.Prime] in
@[simp] lemma cR_pe (i : Fin (n + 1)) (k : Fin n) (i' : Fin (n + 1)) (a : Fin n) (x : Board n) :
    cR n (.inl (i, k), .inr (i', a)) x ↔ i' = i ∧ a = k ∧ x = (i, k) := Iff.rfl
@[simp] lemma cR_pg (i : Fin (n + 1)) (k : Fin n) (i' : Fin (n + 1)) (j : Fin n) (x : Board n) :
    cR n (.inl (i, k), .inl (i', j)) x ↔
      i' = i ∧ x.1 = i ∧ (j = k ∧ k < x.2 ∨ j.val + 1 = k.val ∧ x.2 < k) := Iff.rfl
@[simp] lemma cR_re (a k : Fin n) (i : Fin (n + 1)) (a' : Fin n) (x : Board n) :
    cR n (.inr (a, k), .inr (i, a')) x ↔
      a' = a ∧ (i.val = k.val ∨ i.val = k.val + 1) ∧ x.2 = a ∧ k.val < x.1.val := Iff.rfl
@[simp] lemma cR_rg (a k : Fin n) (i : Fin (n + 1)) (j : Fin n) (x : Board n) :
    cR n (.inr (a, k), .inl (i, j)) x ↔ False := Iff.rfl
@[simp] lemma cNeg_p (π : Fin (n + 1) × Fin n) (h : GHole n) : cNeg n (.inl π, h) ↔ False := by
  rcases h with _ | _ <;> exact Iff.rfl
@[simp] lemma cNeg_re (a k : Fin n) (i : Fin (n + 1)) (a' : Fin n) :
    cNeg n (.inr (a, k), .inr (i, a')) ↔ a' = a ∧ i.val = k.val + 1 := Iff.rfl
@[simp] lemma cNeg_rg (a k : Fin n) (i : Fin (n + 1)) (j : Fin n) :
    cNeg n (.inr (a, k), .inl (i, j)) ↔ False := Iff.rfl
@[simp] lemma gEdge_pe (i : Fin (n + 1)) (k : Fin n) (i' : Fin (n + 1)) (a : Fin n) :
    gEdge n (.inl (i, k)) (.inr (i', a)) ↔ i' = i ∧ a = k := Iff.rfl
@[simp] lemma gEdge_pg (i : Fin (n + 1)) (k : Fin n) (i' : Fin (n + 1)) (j : Fin n) :
    gEdge n (.inl (i, k)) (.inl (i', j)) ↔ i' = i ∧ (j = k ∧ k.val + 1 < n ∨ j.val + 1 = k.val) :=
  Iff.rfl
@[simp] lemma gEdge_re (a k : Fin n) (i : Fin (n + 1)) (a' : Fin n) :
    gEdge n (.inr (a, k)) (.inr (i, a')) ↔ a' = a ∧ (i.val = k.val ∨ i.val = k.val + 1) := Iff.rfl
@[simp] lemma gEdge_rg (a k : Fin n) (i : Fin (n + 1)) (j : Fin n) :
    gEdge n (.inr (a, k)) (.inl (i, j)) ↔ False := Iff.rfl

/-- The route sets. -/
def cSet (y : GPig n × GHole n) : Finset (Board n) := univ.filter (cR n y)

/-- **The chain substitution** (GRAPH-PHP.md §2). -/
def chainSubst (y : GPig n × GHole n) : MvPolynomial (Board n) (ZMod p) :=
  if decide (cNeg n y) then 1 - ∑ x ∈ cSet n y, X x else ∑ x ∈ cSet n y, X x

/-- All variables of one route share a pigeon or a hole. -/
lemma cSet_clique (y : GPig n × GHole n) :
    ∀ x ∈ cSet n y, ∀ x' ∈ cSet n y, x ≠ x' → x.1 = x'.1 ∨ x.2 = x'.2 := by
  intro x hx x' hx' _
  simp only [cSet, mem_filter, mem_univ, true_and] at hx hx'
  obtain ⟨⟨i, k⟩ | ⟨a, k⟩, ⟨i', j⟩ | ⟨i', j⟩⟩ := y
  · simp only [cR_pg] at hx hx'; exact Or.inl (hx.2.1.trans hx'.2.1.symm)
  · simp only [cR_pe] at hx hx'; exact Or.inl (by rw [hx.2.2, hx'.2.2])
  · simp at hx
  · simp only [cR_re] at hx hx'; exact Or.inr (hx.2.2.1.trans hx'.2.2.1.symm)

/-- Off the edges of `G_n` the substitution is `0`. -/
lemma chain_off (π : GPig n) (h : GHole n) (hn : ¬ gEdge n π h) :
    ¬ cNeg n (π, h) ∧ ∀ x, ¬ cR n (π, h) x := by
  obtain ⟨i, k⟩ | ⟨a, k⟩ := π <;> obtain ⟨i', j⟩ | ⟨i', j⟩ := h <;>
    refine ⟨fun hc => ?_, fun x hx => ?_⟩ <;>
    simp only [gEdge_pe, gEdge_pg, gEdge_re, gEdge_rg, cNeg_p, cNeg_re, cNeg_rg, cR_pe, cR_pg,
      cR_re, cR_rg, Prod.ext_iff, Fin.ext_iff, Fin.lt_def] at * <;> omega

lemma chainSubst_zero (y : GPig n × GHole n) (h1 : ¬ cNeg n y) (h2 : ∀ x, ¬ cR n y x) :
    chainSubst (p := p) n y = 0 := by
  have : cSet n y = ∅ := filter_eq_empty_iff.mpr fun x _ => h2 x
  simp [chainSubst, h1, this]

/-- **The product rule for two routes.** -/
lemma FEval.killed_route {D : ℕ} (E : FEval p (Fin (n + 1)) (Fin n) D) (hD : 2 ≤ D)
    (y y' : GPig n × GHole n)
    (hpp : ¬ cNeg n y → ¬ cNeg n y' → ∀ x x', cR n y x → cR n y' x' →
      x ≠ x' ∧ (x.1 = x'.1 ∨ x.2 = x'.2))
    (hpn : ¬ cNeg n y → cNeg n y' → ∀ x, cR n y x → cR n y' x)
    (hnp : cNeg n y → ¬ cNeg n y' → ∀ x, cR n y' x → cR n y x)
    (hnn : ¬ (cNeg n y ∧ cNeg n y')) :
    Killed E.A (chainSubst n y * chainSubst n y') := by
  unfold chainSubst
  by_cases h : cNeg n y <;> by_cases h' : cNeg n y' <;> simp only [h, h', decide_true,
    decide_false, if_true, if_false, Bool.false_eq_true]
  · exact absurd ⟨h, h'⟩ hnn
  · rw [mul_comm]
    exact E.killed_sum_mul_neg hD (fun x hx => by
      simp only [cSet, mem_filter, mem_univ, true_and] at hx ⊢; exact hnp h h' x hx)
      (cSet_clique n y)
  · exact E.killed_sum_mul_neg hD (fun x hx => by
      simp only [cSet, mem_filter, mem_univ, true_and] at hx ⊢; exact hpn h h' x hx)
      (cSet_clique n y')
  · exact E.killed_sum_mul_sum fun x hx x' hx' => by
      simp only [cSet, mem_filter, mem_univ, true_and] at hx hx'
      exact hpp h h' x x' hx hx'

/-- The pigeon `p_{i,k}`'s edge variables sum to pigeon `i`'s board variables. -/
lemma chain_pig_total (i : Fin (n + 1)) (k : Fin n) :
    ∑ h : GHole n, chainSubst (p := p) n (.inl (i, k), h) = ∑ a, X (i, a) := by
  simp only [chainSubst, cNeg_p, decide_false, Bool.false_eq_true, if_false, cSet, sum_filter]
  rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_eq_single i (fun i' hi' => ?_)]
  · refine Fintype.sum_congr _ _ fun a => ?_
    rcases lt_trichotomy a k with hak | rfl | hak
    · have hk : k.val - 1 < n := by omega
      have : a.val < k.val := hak
      rw [Fintype.sum_eq_single (.inl (i, ⟨k.val - 1, hk⟩)) ?_]
      · exact if_pos ⟨rfl, rfl, Or.inr ⟨by show k.val - 1 + 1 = k.val; omega, hak⟩⟩
      · rintro (⟨i₀, j⟩ | ⟨i₀, a₀⟩) hne
        · rw [if_neg]; simp only [cR_pg, not_and, not_or]
          rintro rfl -
          refine ⟨fun hj hka => absurd (hak.trans hka) (lt_irrefl _), fun hj _ => hne ?_⟩
          simp [Fin.ext_iff]; omega
        · rw [if_neg]; simp only [cR_pe, Prod.mk.injEq, not_and]
          rintro - - - rfl; exact lt_irrefl _ hak
    · rw [Fintype.sum_eq_single (.inr (i, a)) ?_]
      · rw [if_pos]; simp
      · rintro (⟨i₀, j⟩ | ⟨i₀, a₀⟩) hne
        · rw [if_neg]; simp only [cR_pg, not_and, not_or]
          rintro - - ; exact ⟨fun _ h => lt_irrefl _ h, fun _ h => lt_irrefl _ h⟩
        · rw [if_neg]; simp only [cR_pe, not_and]
          rintro rfl rfl; simp at hne
    · rw [Fintype.sum_eq_single (.inl (i, k)) ?_]
      · rw [if_pos]; simp [hak]
      · rintro (⟨i₀, j⟩ | ⟨i₀, a₀⟩) hne
        · rw [if_neg]; simp only [cR_pg, not_and, not_or]
          rintro rfl -
          refine ⟨fun hj _ => hne (by rw [hj]), fun _ hka => absurd (hak.trans hka) (lt_irrefl _)⟩
        · rw [if_neg]; simp only [cR_pe, Prod.mk.injEq, not_and]
          rintro - - - rfl; exact lt_irrefl _ hak
  · refine Fintype.sum_eq_zero _ fun a => Fintype.sum_eq_zero _ fun h => if_neg ?_
    rcases h with ⟨i₀, j⟩ | ⟨i₀, a₀⟩
    · simp only [cR_pg, not_and]; intro _ h; exact absurd h hi'
    · simp only [cR_pe, Prod.mk.injEq, not_and]; intro _ _ h; exact absurd h hi'

/-- The filler `r_{a,k}`'s two edge variables are `S` and `1 − S`. -/
lemma chain_fill_total (a k : Fin n) :
    ∑ h : GHole n, chainSubst (p := p) n (.inr (a, k), h) = 1 := by
  rw [Fintype.sum_eq_add (.inr (k.castSucc, a)) (.inr (k.succ, a))
    (by simp [Fin.ext_iff]) ?_]
  · have hS : cSet n (.inr (a, k), .inr (k.castSucc, a)) =
        cSet n (.inr (a, k), .inr (k.succ, a)) := by
      ext x; simp [cSet]
    rw [chainSubst, chainSubst, if_neg (by simp), if_pos (by simp), hS]
    ring
  · rintro (⟨i, j⟩ | ⟨i, a'⟩) ⟨h1, h2⟩
    · exact chainSubst_zero n _ (by simp) (by simp)
    · refine chainSubst_zero n _ ?_ ?_
      · simp only [cNeg_re, not_and]; rintro rfl hi
        exact h2 (by simp [Fin.ext_iff, hi])
      · simp only [cR_re, not_and]; rintro x rfl hi
        rcases hi with hi | hi
        · exact absurd (by simp [Fin.ext_iff, hi]) h1
        · exact absurd (by simp [Fin.ext_iff, hi]) h2

/-- Degree, Boolean and exclusiveness data for Corollary C2. -/
lemma chain_excl {D : ℕ} (E : FEval p (Fin (n + 1)) (Fin n) D) (y : GPig n × GHole n) :
    ∀ x ∈ cSet n y, ∀ x' ∈ cSet n y, x ≠ x' → Killed E.toWEval.A (X x * X x') :=
  fun x hx x' hx' hne => E.killed_pair hne (cSet_clique n y x hx x' hx' hne)

/-- **Lemma S.**  An evaluation of functional pigeonhole on the complete board
`(n+1) × n` gives a Definition W evaluation of functional pigeonhole on `G_n`, with the same
`V`, `U` and degree `D`; every clause of `G_n` is used narrow except the pigeon clauses, which
are summed. -/
def FEval.chain {D : ℕ} (E : FEval p (Fin (n + 1)) (Fin n) D) (hD : 2 ≤ D) :
    WEval p (GFPHP (gEdge n)) D :=
  E.toWEval.pullbackSum hD (cSet n) (fun y => decide (cNeg n y)) (chain_excl n E) (by
    rintro C ((⟨π, rfl⟩ | ⟨π, π', h, hne, he, he', rfl⟩) | ⟨π, h, h', hne, he, he', rfl⟩)
    · -- pigeon clauses: summed
      refine Or.inr ⟨_, rfl, ?_⟩
      change Killed E.A (bind₁ (chainSubst (p := p) n) _)
      rw [sum_posClause_image, map_sub, map_one, map_sum]
      simp only [bind₁_X_right]
      rw [sum_filter_of_ne (fun h _ hne => ?_)]
      swap
      · by_contra hn
        obtain ⟨h1, h2⟩ := chain_off n π h hn
        exact hne (chainSubst_zero n _ h1 h2)
      rcases π with ⟨i, k⟩ | ⟨a, k⟩
      · rw [chain_pig_total]; exact E.total i
      · rw [chain_fill_total, sub_self]; exact killed_zero
    · -- collision clauses
      refine Or.inl ⟨negPairT_card _ _, ?_⟩
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      refine E.killed_route n hD _ _ ?_ ?_ ?_ ?_ <;>
      obtain ⟨i, k⟩ | ⟨a, k⟩ := π <;> obtain ⟨i', k'⟩ | ⟨a', k'⟩ := π' <;>
        obtain ⟨i₀, j⟩ | ⟨i₀, a₀⟩ := h <;>
        intros <;>
        simp only [gEdge_pe, gEdge_pg, gEdge_re, gEdge_rg, cNeg_p, cNeg_re, cNeg_rg, cR_pe, cR_pg,
          cR_re, cR_rg, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.ext_iff,
          Fin.ext_iff, Fin.lt_def, false_and, and_false, not_false_eq_true] at * <;> omega
    · -- functional clauses
      refine Or.inl ⟨negPairT_card _ _, ?_⟩
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      refine E.killed_route n hD _ _ ?_ ?_ ?_ ?_ <;>
      obtain ⟨i, k⟩ | ⟨a, k⟩ := π <;> obtain ⟨i₀, j⟩ | ⟨i₀, a₀⟩ := h <;>
        obtain ⟨i₁, j'⟩ | ⟨i₁, a₁⟩ := h' <;>
        intros <;>
        simp only [gEdge_pe, gEdge_pg, gEdge_re, gEdge_rg, cNeg_p, cNeg_re, cNeg_rg, cR_pe, cR_pg,
          cR_re, cR_rg, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.ext_iff,
          Fin.ext_iff, Fin.lt_def, false_and, and_false, not_false_eq_true] at * <;> omega)

/-- `PHP(G_n)` is a 3-CNF: every pigeon of `G_n` has at most three edges. -/
lemma gEdge_card_le (π : GPig n) : (univ.filter (gEdge n π)).card ≤ 3 := by
  rcases π with ⟨i, k⟩ | ⟨a, k⟩
  · have hk : k.val - 1 < n := by omega
    refine (card_le_card (s := _) (t := ({.inr (i, k), .inl (i, k), .inl (i, ⟨k.val - 1, hk⟩)} : Finset (GHole n)))
      fun h hh => ?_).trans (card_le_three)
    simp only [mem_filter, mem_univ, true_and] at hh
    rcases h with ⟨i', j⟩ | ⟨i', a⟩
    · simp only [gEdge_pg] at hh
      simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq,
        Fin.ext_iff, false_or]
      omega
    · simp only [gEdge_pe] at hh
      simp [hh.1, hh.2]
  · refine (card_le_card (s := _) (t := ({.inr (k.castSucc, a), .inr (k.succ, a)} :
      Finset (GHole n))) fun h hh => ?_).trans (card_le_two.trans (by norm_num))
    simp only [mem_filter, mem_univ, true_and] at hh
    rcases h with ⟨i', j⟩ | ⟨i', a'⟩
    · simp at hh
    · simp only [gEdge_re] at hh
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
        Fin.coe_castSucc, Fin.val_succ]
      omega

lemma GFPHP_width (C) (hC : C ∈ GFPHP (gEdge n)) : C.card ≤ 3 := by
  rcases hC with ((⟨π, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩)
  · exact (posClause_card_le _ π).trans (gEdge_card_le n π)
  all_goals exact negPairT_card _ _

end Chain

-- Legacy alternate theorem omitted from the endpoint-specific independent port.





















end TheoremP
