module

public import TheoremP.GraphPHP

@[expose] public section

/-!
# Lemma DM and Theorem X: graph pigeonhole from a model of the complete digraph
(notes `lines/L5-ac0p-frege/EXPANDER-PHP.md` §§1–3)

A bipartite graph `H` with one more pigeon than holes and a matching `μ` covering the holes is
written with holes `Q` and pigeons `Option Q`: the pigeon `some y` is the one matched to `y`,
and `none` is the unmatched pigeon `p₀`.  `G : Option Q → Q → Prop` is the edge relation, and
an edge `(y, y′)` with `y ≠ some y′` is the arc `y → y′` of the digraph `D(H, μ)`.

**Reformulation (noted for the PR).**  A model of the complete digraph (EXPANDER-PHP.md §1:
branch sets made of an out-tree and an in-tree, connecting paths) is used only through the
routes it defines.  `RouteModel` records exactly what the proof of Lemma DM reads off them:
for each pair `(i, a)` of the board that moves (`i ≠` the home pigeon `a.succ` of hole `a`) the
next vertex `next (i, a) y` of its route after `y`, and the roots `ρ_a`.  Its fields are the
local facts used in steps 1–3 of the proof (exclusive families at each vertex, the routes of
`p₀` leave `0`, two routes that enter one vertex from different predecessors are exclusive,
a route that enters a vertex leaves it unless it ends at its root, and the routes that leave
`ρ_a` are those of the home pigeon of `a`).  A geometric model gives a `RouteModel`; that
translation is not formalized here.

* **Lemma DM** (`FEval.route`): an evaluation of functional pigeonhole on the complete board
  `(n+1) × n` gives a Definition W evaluation of `GFPHP G` with the same `V`, `U`, `D`.  It is
  Corollary C2 (`WEval.pullbackSum`) for the route-sum substitution.
* **Theorem X, end to end** (`theoremX`).

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

variable {p : ℕ} [Fact p.Prime]

/-- A route model of size `n` of the complete digraph in `D(H, μ)` (see the module doc). -/
structure RouteModel (Q : Type) [Fintype Q] (G : Option Q → Q → Prop) (n : ℕ) where
  /-- The vertex after `y` on the route of the pair `x`, if the route leaves `y`. -/
  next : Board n → Option Q → Option Q
  /-- The root `ρ_a` of the branch set of hole `a` (the root of `p₀`'s branch set is `none`). -/
  root : Fin n → Q
  /-- `μ ⊆ H`. -/
  stay : ∀ y, G (some y) y
  /-- Routes use arcs of `D(H, μ)`. -/
  arc : ∀ x y y', next x y = some y' → G y y'
  noloop : ∀ x y, next x (some y) ≠ some y
  /-- A pigeon in its home hole does not move. -/
  home : ∀ a y, next (a.succ, a) y = none
  /-- Step 1: the pairs leaving one vertex share a pigeon or a hole pairwise. -/
  clique : ∀ x x' y, next x y ≠ none → next x' y ≠ none → x ≠ x' → x.1 = x'.1 ∨ x.2 = x'.2
  /-- The routes leaving `0` are those of `p₀ = 0`. -/
  start : ∀ x, next x none ≠ none ↔ x.1 = 0
  /-- Step 3: routes entering one vertex from different predecessors are exclusive. -/
  enter : ∀ x x' u u' y, next x u = some y → next x' u' = some y → u ≠ u' →
    x ≠ x' ∧ (x.1 = x'.1 ∨ x.2 = x'.2)
  /-- Step 3: a route that enters a vertex leaves it, unless it ends there at its root. -/
  cont : ∀ x u y, next x u = some y → next x (some y) ≠ none ∨ y = root x.2
  /-- The routes leaving `ρ_a` are those of the home pigeon of `a`. -/
  atRoot : ∀ a x, next x (some (root a)) ≠ none ↔ (x.1 = a.succ ∧ x.2 ≠ a)

namespace RouteModel
variable {Q : Type} [Fintype Q] {G : Option Q → Q → Prop} {n : ℕ} (M : RouteModel Q G n)

/-- `A(y)`: the pairs whose route leaves `y`. -/
def out (y : Option Q) : Finset (Board n) := univ.filter fun x => M.next x y ≠ none
/-- `A(y → y′)`. -/
def arcSet (y : Option Q) (y' : Q) : Finset (Board n) := univ.filter fun x => M.next x y = some y'

/-- The route sets of the edges of `H`: `A(y)` for the matching edge (negated), `A(y → y′)`
otherwise. -/
def aset (e : Option Q × Q) : Finset (Board n) :=
  if e.1 = some e.2 then M.out e.1 else M.arcSet e.1 e.2

/-- **The route-sum substitution** (EXPANDER-PHP.md §2). -/
def subst (e : Option Q × Q) : MvPolynomial (Board n) (ZMod p) :=
  if decide (e.1 = some e.2) then 1 - ∑ x ∈ M.aset e, X x else ∑ x ∈ M.aset e, X x

lemma arcSet_sub_out (y : Option Q) (y' : Q) : M.arcSet y y' ⊆ M.out y := fun x hx => by
  simp only [arcSet, out, mem_filter, mem_univ, true_and] at hx ⊢; rw [hx]; simp

lemma aset_sub_out (e : Option Q × Q) : M.aset e ⊆ M.out e.1 := by
  unfold aset; split_ifs
  · exact Subset.rfl
  · exact M.arcSet_sub_out _ _

lemma out_clique (y : Option Q) :
    ∀ x ∈ M.out y, ∀ x' ∈ M.out y, x ≠ x' → x.1 = x'.1 ∨ x.2 = x'.2 := by
  intro x hx x' hx' hne
  simp only [out, mem_filter, mem_univ, true_and] at hx hx'
  exact M.clique x x' y hx hx' hne

lemma arcSet_self (y : Q) : M.arcSet (some y) y = ∅ :=
  filter_eq_empty_iff.mpr fun x _ => M.noloop x y

lemma subst_off (y : Option Q) (y' : Q) (hn : ¬ G y y') : M.subst (p := p) (y, y') = 0 := by
  have h1 : y ≠ some y' := by rintro rfl; exact hn (M.stay y')
  have h2 : M.arcSet y y' = ∅ := filter_eq_empty_iff.mpr fun x _ h => hn (M.arc x y y' h)
  simp [subst, aset, h1, h2]

lemma sum_arcSet {R : Type} [AddCommMonoid R] (y : Option Q) (f : Board n → R) :
    ∑ y' : Q, ∑ x ∈ M.arcSet y y', f x = ∑ x ∈ M.out y, f x := by
  simp only [arcSet, out, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  cases h : M.next x y <;> simp

lemma subst_some (y₀ y' : Q) :
    M.subst (p := p) (some y₀, y') =
      (if y' = y₀ then 1 - ∑ x ∈ M.out (some y₀), X x else 0) + ∑ x ∈ M.arcSet (some y₀) y', X x := by
  by_cases h : y' = y₀
  · subst h; simp [subst, aset, M.arcSet_self]
  · have : ¬ (some y₀ = some y') := fun h' => h (Option.some_injective _ h').symm
    simp [subst, aset, h, this]

lemma subst_stay (y : Q) :
    M.subst (p := p) (some y, y) = 1 - ∑ x ∈ M.out (some y), X x := by
  simp [subst, aset]

lemma subst_arc (y : Option Q) (y' : Q) (h : y ≠ some y') :
    M.subst (p := p) (y, y') = ∑ x ∈ M.arcSet y y', X x := by
  simp [subst, aset, h]

lemma out_none : M.out none = univ.filter fun x : Board n => x.1 = 0 := by
  ext x; simp [out, M.start x]

lemma out_root (a : Fin n) :
    M.out (some (M.root a)) = univ.filter fun x : Board n => x.1 = a.succ ∧ x.2 ≠ a := by
  ext x; simp only [out, mem_filter, mem_univ, true_and]; exact M.atRoot a x

lemma sum_out_root (a : Fin n) :
    ∑ x ∈ M.out (some (M.root a)), (X x : MvPolynomial (Board n) (ZMod p)) =
      ∑ b, X (a.succ, b) - X (a.succ, a) := by
  rw [M.out_root, sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single a.succ]
  · rw [← sum_erase_eq_sub (mem_univ a), ← sum_filter]
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  · intro i hi; simp [hi]

end RouteModel

/-! ### Lemma DM -/

section DM
variable {Q : Type} [Fintype Q] {G : Option Q → Q → Prop} {n : ℕ} (M : RouteModel Q G n)
  {D : ℕ} (E : FEval p (Fin (n + 1)) (Fin n) D)

/-- A route that ends at the root of its hole collides with nobody who stays there. -/
lemma FEval.killed_end (hD : 2 ≤ D) {x : Board n} (hx : x.1 ≠ x.2.succ) :
    Killed E.A (X x * (1 - ∑ x' ∈ M.out (some (M.root x.2)), X x')) := by
  rw [M.sum_out_root,
    show (X x : MvPolynomial (Board n) (ZMod p)) * (1 - (∑ b, X (x.2.succ, b) - X (x.2.succ, x.2)))
      = (-1 : ZMod p) • (X x * ((∑ b, X (x.2.succ, b)) - 1)) + X x * X (x.2.succ, x.2) by
      rw [neg_one_smul]; ring]
  refine Killed.add (Killed.smul ?_ _) (E.killed_pair (fun h => hx (by rw [h])) (Or.inr rfl))
  exact RKill.of_killed (e := 1) (E.total _) ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => by simp [totalDegree_X]))
    (by simp))) (X x) (by rw [totalDegree_X]; omega)

/-- Collisions between the pigeon that stays at `y` and one that enters it. -/
lemma FEval.killed_stay_enter (hD : 2 ≤ D) (y : Q) (u : Option Q) :
    Killed E.A ((1 - ∑ x ∈ M.out (some y), X x) * ∑ x ∈ M.arcSet u y, X x) := by
  rw [← sum_filter_add_sum_filter_not (M.arcSet u y) (· ∈ M.out (some y)), mul_add]
  refine Killed.add ?_ ?_
  · rw [mul_comm]
    exact E.killed_sum_mul_neg hD (fun x hx => (mem_filter.mp hx).2) (M.out_clique _)
  · rw [mul_sum]
    refine Killed.sum _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    simp only [RouteModel.arcSet, mem_filter, mem_univ, true_and] at hx1
    have hroot : y = M.root x.2 := by
      rcases M.cont x u y hx1 with h | h
      · exact absurd (by simpa [RouteModel.out] using h) hx2
      · exact h
    have hmove : x.1 ≠ x.2.succ := by
      intro h
      have := M.home x.2 u
      rw [show (x.2.succ, x.2) = x by rw [← h]] at this
      rw [this] at hx1; exact absurd hx1 (by simp)
    subst hroot
    rw [mul_comm]; exact E.killed_end M hD hmove

lemma FEval.route_pig (π : Option Q) :
    Killed E.A (∑ y', M.subst (p := p) (π, y') - 1) := by
  rcases π with _ | y₀
  · have : ∀ y', M.subst (p := p) (none, y') = ∑ x ∈ M.arcSet none y', X x := fun y' => by
      simp [RouteModel.subst, RouteModel.aset]
    simp only [this, M.sum_arcSet, M.out_none, sum_filter, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single 0 (fun i hi => by simp [hi])]
    simpa using E.total 0
  · simp only [M.subst_some, sum_add_distrib, sum_ite_eq', mem_univ, if_true, M.sum_arcSet,
      sub_add_cancel, sub_self]
    exact killed_zero

lemma FEval.route_coll (hD : 2 ≤ D) (y y' : Option Q) (h : Q) (hne : y ≠ y') :
    Killed E.A (M.subst (p := p) (y, h) * M.subst (y', h)) := by
  by_cases hy : y = some h
  · subst hy
    have hy' : ¬ (y' = some h) := fun h' => hne h'.symm
    rw [M.subst_stay, M.subst_arc _ _ hy']
    exact E.killed_stay_enter M hD h y'
  · by_cases hy' : y' = some h
    · subst hy'
      rw [M.subst_stay, M.subst_arc _ _ hy, mul_comm]
      exact E.killed_stay_enter M hD h y
    · rw [M.subst_arc _ _ hy, M.subst_arc _ _ hy']
      refine E.killed_sum_mul_sum fun x hx x' hx' => ?_
      simp only [RouteModel.arcSet, mem_filter, mem_univ, true_and] at hx hx'
      exact M.enter x x' y y' h hx hx' hne

lemma FEval.route_func (hD : 2 ≤ D) (y : Option Q) (h h' : Q) (hne : h ≠ h') :
    Killed E.A (M.subst (p := p) (y, h) * M.subst (y, h')) := by
  by_cases hy : y = some h
  · subst hy
    have hy' : ¬ (some h = some h') := fun e => hne (Option.some_injective _ e)
    rw [M.subst_stay, M.subst_arc _ _ hy', mul_comm]
    exact E.killed_sum_mul_neg hD (M.arcSet_sub_out _ _) (M.out_clique _)
  · by_cases hy' : y = some h'
    · subst hy'
      rw [M.subst_stay, M.subst_arc _ _ hy]
      exact E.killed_sum_mul_neg hD (M.arcSet_sub_out _ _) (M.out_clique _)
    · rw [M.subst_arc _ _ hy, M.subst_arc _ _ hy']
      refine E.killed_sum_mul_sum fun x hx x' hx' => ⟨fun hxx => ?_,
        M.out_clique y x (M.arcSet_sub_out _ _ hx) x' (M.arcSet_sub_out _ _ hx') fun hxx => ?_⟩ <;>
      · subst hxx
        simp only [RouteModel.arcSet, mem_filter, mem_univ, true_and] at hx hx'
        exact hne (Option.some_injective _ (hx.symm.trans hx'))

/-- **Lemma DM.**  A route model of size `n` turns an evaluation of functional pigeonhole on
the complete board `(n+1) × n` into a Definition W evaluation of `GFPHP G`, with the same
`V`, `U` and degree. -/
def FEval.route (hD : 2 ≤ D) : WEval p (GFPHP G) D :=
  E.toWEval.pullbackSum hD M.aset (fun e => decide (e.1 = some e.2))
    (fun e x hx x' hx' hne => E.killed_pair hne
      (M.out_clique _ x (M.aset_sub_out e hx) x' (M.aset_sub_out e hx') hne)) (by
    rintro C ((⟨π, rfl⟩ | ⟨y, y', h, hne, -, -, rfl⟩) | ⟨y, h, h', hne, -, -, rfl⟩)
    · refine Or.inr ⟨_, rfl, ?_⟩
      change Killed E.A (bind₁ (M.subst (p := p)) _)
      rw [sum_posClause_image, map_sub, map_one, map_sum]
      simp only [bind₁_X_right]
      rw [sum_filter_of_ne (fun h _ hne => ?_)]
      · exact E.route_pig M π
      · by_contra hn; exact hne (M.subst_off _ _ hn)
    · refine Or.inl ⟨negPairT_card _ _, ?_⟩
      change Killed E.A (bind₁ (M.subst (p := p)) _)
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      exact E.route_coll M hD y y' h hne
    · refine Or.inl ⟨negPairT_card _ _, ?_⟩
      change Killed E.A (bind₁ (M.subst (p := p)) _)
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      exact E.route_func M hD y h h' hne)

end DM

/-! ### Non-vacuity: the complete board is a route model of itself -/

/-- The vertex of `D(K_{n+1,n}, μ)` of board pigeon `i`: `0` for `i = 0`, hole `b` for `b.succ`. -/
def vtx {n : ℕ} (i : Fin (n + 1)) : Option (Fin n) := Fin.cases none some i

lemma vtx_eq_some {n : ℕ} (i : Fin (n + 1)) (b : Fin n) : vtx i = some b ↔ i = b.succ := by
  induction i using Fin.cases <;> simp [vtx, eq_comm]

lemma vtx_eq_none {n : ℕ} (i : Fin (n + 1)) : vtx i = none ↔ i = 0 := by
  induction i using Fin.cases <;> simp [vtx, Fin.succ_ne_zero]

lemma vtx_inj {n : ℕ} {i j : Fin (n + 1)} (h : vtx i = vtx j) : i = j := by
  induction j using Fin.cases with
  | zero => exact (vtx_eq_none i).mp h
  | succ b => exact (vtx_eq_some i b).mp h

/-- Every moving pair goes by one arc from its pigeon's vertex to its hole.  This is the
complete graph `K_{n+1,n}` with the matching `b.succ ↔ b`, so `RouteModel` is not vacuous. -/
def RouteModel.complete (n : ℕ) : RouteModel (Fin n) (fun _ _ => True) n where
  next x y := if x.1 ≠ x.2.succ ∧ y = vtx x.1 then some x.2 else none
  root a := a
  stay _ := trivial
  arc _ _ _ _ := trivial
  noloop x y := by
    split_ifs with hc
    · intro h
      have h2 : x.2 = y := Option.some_injective _ h
      exact hc.1 ((vtx_eq_some _ _).mp hc.2.symm ▸ h2 ▸ rfl)
    · simp
  home a y := by simp
  clique x x' y hx hx' _ := by
    simp only [ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at hx hx'
    exact Or.inl (vtx_inj (hx.2.symm.trans hx'.2))
  start x := by
    simp only [ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]
    constructor
    · rintro ⟨-, h⟩; exact (vtx_eq_none _).mp h.symm
    · intro h; refine ⟨by rw [h]; exact (Fin.succ_ne_zero _).symm, ?_⟩
      rw [h]; rfl
  enter x x' u u' y hx hx' huu := by
    split_ifs at hx hx' with h1 h2
    · have e1 : x.2 = y := Option.some_injective _ hx
      have e2 : x'.2 = y := Option.some_injective _ hx'
      refine ⟨fun hxx => huu ?_, Or.inr (e1.trans e2.symm)⟩
      rw [h1.2, h2.2, hxx]
  cont x u y hx := by
    split_ifs at hx
    exact Or.inr (Option.some_injective _ hx).symm
  atRoot a x := by
    simp only [ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : x.1 = a.succ := (vtx_eq_some _ _).mp h2.symm
      exact ⟨h3, fun h => h1 (by rw [h3, h])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h2 (Fin.succ_injective _ (h.symm.trans h1)), ?_⟩
      exact ((vtx_eq_some _ _).mpr h1).symm

-- Legacy alternate theorem omitted from the endpoint-specific independent port.






















end TheoremP
