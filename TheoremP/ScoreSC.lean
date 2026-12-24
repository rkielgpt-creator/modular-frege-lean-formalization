module

public import TheoremP.GraphPHP

@[expose] public section

/-!
# Corollary SC: tournament score principles from onto pigeonhole
(notes `lines/L5-ac0p-frege/HARVEST-2.md` §1)

* `OEval p P H D`: a Definition W evaluation of onto-FPHP (an `FEval` that also kills the hole
  totalities `∑_i x_{i,a} − 1`).  Theorem B's evaluation is of this kind; it is **not** in Lean,
  so here it is a hypothesis.
* `GOnto G`: the perfect matching formula of a bipartite graph `G` (both sides total, both
  sides exclusive), and `WEval.gonto`: Corollary C2 for it, reduced to four families of kills.
* `Score P M TP TQ`: the slot form of the tournament score principle on `n = |P| + M`
  vertices built from a relation `TP` on the pigeons and `TQ` on the holes (for tournaments
  this is HARVEST-2's instance: pigeon `p` has `out_{TP}(p) + M − 1` slots, hole `h` has
  `out_{TQ}(h) + 1`, and there are `|P| − M` more edges than slots).
* `OEval.score`: the substitution of HARVEST-2 §1 (edges inside `P` or `Q` to the winner's own
  slot; the edge `{p, h_j}` to `p`'s slot `j` as `∑_{j'>j} x_{p,j'}`, to `p`'s slot `j−1` as
  `∑_{j'<j} x_{p,j'}`, and to `h_j`'s extra slot as `x_{p,j}`) turns an onto-FPHP evaluation
  into one of `Score` through the **same** degree, with the same `V` and `U`.
* **`corollarySC`**: every depth-`d` refutation of `Score` in Xiao's written trees has size
  `> 2^r` when an onto-FPHP evaluation through `D ≥ 16 (3(r+1)(p−1))^d` exists.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

/-- An evaluation of onto functional pigeonhole: an `FEval` that also kills hole totality. -/
structure OEval (p : ℕ) [Fact p.Prime] (P H : Type) [Fintype P] [Fintype H] (D : ℕ)
    extends FEval p P H D where
  onto : ∀ a : H, Killed A ((∑ i : P, X (i, a)) - 1)

/-! ### Perfect matching formulas of bipartite graphs -/

section GOnto
variable {p : ℕ} [Fact p.Prime] {L R : Type} [Fintype L] [Fintype R]

/-- The perfect matching formula of the bipartite graph `G`. -/
def GOnto (G : L → R → Prop) : CNF (L × R) :=
  GFPHP G ∪ {C | ∃ a, C = posClause ((univ.filter (G · a)).image fun i => (i, a))}

/-- **Corollary C2 for perfect matching formulas.** -/
def WEval.gonto {σ : Type} {F : CNF σ} {D : ℕ} (E : WEval p F D) (hD : 2 ≤ D)
    (G : L → R → Prop) (Aset : L × R → Finset σ) (neg : L × R → Bool)
    (excl : ∀ y, ∀ x ∈ Aset y, ∀ x' ∈ Aset y, x ≠ x' → Killed E.A (X x * X x'))
    (s : L × R → MvPolynomial σ (ZMod p))
    (hs : ∀ y, s y = if neg y then 1 - ∑ x ∈ Aset y, X x else ∑ x ∈ Aset y, X x)
    (tl : ∀ l, Killed E.A ((∑ r ∈ univ.filter (G l), s (l, r)) - 1))
    (tr : ∀ r, Killed E.A ((∑ l ∈ univ.filter (G · r), s (l, r)) - 1))
    (el : ∀ l r r', r ≠ r' → G l r → G l r' → Killed E.A (s (l, r) * s (l, r')))
    (er : ∀ l l' r, l ≠ l' → G l r → G l' r → Killed E.A (s (l, r) * s (l', r))) :
    WEval p (GOnto G) D :=
  E.pullbackSum hD Aset neg excl (by
    have hs' : (fun y => if neg y then 1 - ∑ x ∈ Aset y, X x else ∑ x ∈ Aset y, X x) = s :=
      funext fun y => (hs y).symm
    rw [hs']
    rintro C (((⟨l, rfl⟩ | ⟨l, l', r, hne, hG, hG', rfl⟩) | ⟨l, r, r', hne, hG, hG', rfl⟩) |
      ⟨r, rfl⟩)
    · refine Or.inr ⟨_, rfl, ?_⟩
      rw [map_sub, map_one, map_sum, sum_posClause_image G l (fun x => bind₁ s (X x))]
      simp only [bind₁_X_right]
      convert tl l
    · refine Or.inl ⟨negPairT_card _ _, ?_⟩
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      exact er l l' r hne hG hG'
    · refine Or.inl ⟨negPairT_card _ _, ?_⟩
      rw [violation_negPairT (by simp [hne]), map_mul, bind₁_X_right, bind₁_X_right]
      exact el l r r' hne hG hG'
    · refine Or.inr ⟨_, rfl, ?_⟩
      rw [map_sub, map_one, map_sum, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      simp only [bind₁_X_right]
      convert tr r)

end GOnto

/-! ### The tournament score principle -/

section Score
variable (P : Type) [Fintype P] (M : ℕ) (TP : P → P → Prop) (TQ : Fin M → Fin M → Prop)

/-- Edges inside `P`, as (winner, loser). -/
abbrev SP := {x : P × P // TP x.1 x.2}
/-- Edges inside `Q = Fin M`, as (winner, loser). -/
abbrev SQ := {x : Fin M × Fin M // TQ x.1 x.2}
/-- The edges of `K_n`: inside `P`, inside `Q`, and between. -/
abbrev SEdge := SP P TP ⊕ SQ M TQ ⊕ (P × Fin M)
/-- The slots: one per win inside `P` or `Q` (owned by the winner), `M − 1` more per pigeon,
one extra per hole. -/
abbrev SSlot := SP P TP ⊕ SQ M TQ ⊕ (P × Fin (M - 1)) ⊕ Fin M

/-- An edge may use any slot of either of its ends. -/
def sAdj : SEdge P M TP TQ → SSlot P M TP TQ → Prop
  | .inl x, .inl y => y.1.1 = x.1.1 ∨ y.1.1 = x.1.2
  | .inl _, .inr (.inl _) => False
  | .inl x, .inr (.inr (.inl (q, _))) => q = x.1.1 ∨ q = x.1.2
  | .inl _, .inr (.inr (.inr _)) => False
  | .inr (.inl _), .inl _ => False
  | .inr (.inl x), .inr (.inl y) => y.1.1 = x.1.1 ∨ y.1.1 = x.1.2
  | .inr (.inl _), .inr (.inr (.inl _)) => False
  | .inr (.inl x), .inr (.inr (.inr h)) => h = x.1.1 ∨ h = x.1.2
  | .inr (.inr (q, _)), .inl y => y.1.1 = q
  | .inr (.inr (_, h)), .inr (.inl y) => y.1.1 = h
  | .inr (.inr (q, _)), .inr (.inr (.inl (q', _))) => q' = q
  | .inr (.inr (_, h)), .inr (.inr (.inr h')) => h' = h

/-- The slot form of the tournament score principle. -/
def Score : CNF (SEdge P M TP TQ × SSlot P M TP TQ) := GOnto (sAdj P M TP TQ)

variable {P M TP TQ}

/-- Edges inside `P` or `Q` go to the winner's own slot (the constant `1`). -/
def sOne : SEdge P M TP TQ × SSlot P M TP TQ → Bool
  | (.inl x, .inl y) => decide (x = y)
  | (.inr (.inl x), .inr (.inl y)) => decide (x = y)
  | _ => false

/-- The route sets of the edges between `P` and `Q`. -/
def sSet : SEdge P M TP TQ × SSlot P M TP TQ → Finset (P × Fin M)
  | (.inr (.inr (q, h)), .inr (.inr (.inl (q', s)))) =>
      if q' = q then
        (if s.val = h.val then (univ.filter (h < ·)).image (q, ·)
        else if s.val + 1 = h.val then (univ.filter (· < h)).image (q, ·) else ∅)
      else ∅
  | (.inr (.inr (q, h)), .inr (.inr (.inr h'))) => if h' = h then {(q, h)} else ∅
  | _ => ∅

end Score

/-! ### The substitution and its kills -/

section Subst
variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {M : ℕ} {TP : P → P → Prop}
  {TQ : Fin M → Fin M → Prop}

/-- The substitution of Corollary SC (in the form of Corollary C2). -/
def ssub (y : SEdge P M TP TQ × SSlot P M TP TQ) : MvPolynomial (P × Fin M) (ZMod p) :=
  if sOne y then 1 - ∑ x ∈ sSet y, X x else ∑ x ∈ sSet y, X x

/-- `∑_{j > h} x_{q,j}`. -/
def sA (q : P) (h : Fin M) : MvPolynomial (P × Fin M) (ZMod p) :=
  ∑ j ∈ univ.filter (h < ·), X (q, j)
/-- `∑_{j < h} x_{q,j}`. -/
def sB (q : P) (h : Fin M) : MvPolynomial (P × Fin M) (ZMod p) :=
  ∑ j ∈ univ.filter (· < h), X (q, j)

lemma sum_row_image (q : P) (S : Finset (Fin M)) :
    ∑ x ∈ S.image (q, ·), (X x : MvPolynomial (P × Fin M) (ZMod p)) = ∑ j ∈ S, X (q, j) :=
  sum_image fun _ _ _ _ h => (Prod.mk.inj h).2

lemma ssub_PP (x : SP P TP) (r : SSlot P M TP TQ) :
    ssub (p := p) (.inl x, r) = if r = .inl x then 1 else 0 := by
  rcases r with y | y | y | y <;> simp [ssub, sOne, sSet, eq_comm]

lemma ssub_QQ (x : SQ M TQ) (r : SSlot P M TP TQ) :
    ssub (p := p) (.inr (.inl x), r) = if r = .inr (.inl x) then 1 else 0 := by
  rcases r with y | y | y | y <;> simp [ssub, sOne, sSet, eq_comm]

lemma ssub_atPP (y : SP P TP) (l : SEdge P M TP TQ) :
    ssub (p := p) (l, .inl y) = if l = .inl y then 1 else 0 := by
  rcases l with x | x | x <;> simp [ssub, sOne, sSet]

lemma ssub_atQQ (y : SQ M TQ) (l : SEdge P M TP TQ) :
    ssub (p := p) (l, .inr (.inl y)) = if l = .inr (.inl y) then 1 else 0 := by
  rcases l with x | x | x <;> simp [ssub, sOne, sSet]

lemma ssub_PQ_PQ (q : P) (h : Fin M) (q' : P) (s : Fin (M - 1)) :
    ssub (p := p) (TP := TP) (TQ := TQ) (.inr (.inr (q, h)), .inr (.inr (.inl (q', s)))) =
      if q' = q then (if s.val = h.val then sA q h else if s.val + 1 = h.val then sB q h else 0)
      else 0 := by
  simp only [ssub, sOne, sSet, Bool.false_eq_true, if_false]
  split_ifs <;> simp [sum_row_image, sA, sB]

lemma ssub_PQ_Ex (q : P) (h h' : Fin M) :
    ssub (p := p) (TP := TP) (TQ := TQ) (.inr (.inr (q, h)), .inr (.inr (.inr h'))) =
      if h' = h then X (q, h) else 0 := by
  simp only [ssub, sOne, sSet, Bool.false_eq_true, if_false]
  split_ifs <;> simp

lemma ssub_PQ_PP (q : P) (h : Fin M) (y : SP P TP) :
    ssub (p := p) (TQ := TQ) (.inr (.inr (q, h)), .inl y) = (0 : MvPolynomial (P × Fin M) (ZMod p)) := by
  simp [ssub, sOne, sSet]

lemma ssub_PQ_QQ (q : P) (h : Fin M) (y : SQ M TQ) :
    ssub (p := p) (TP := TP) (.inr (.inr (q, h)), .inr (.inl y)) =
      (0 : MvPolynomial (P × Fin M) (ZMod p)) := by
  simp [ssub, sOne, sSet]

lemma sSet_fst {y : SEdge P M TP TQ × SSlot P M TP TQ} {x x' : P × Fin M} (hx : x ∈ sSet y)
    (hx' : x' ∈ sSet y) : x.1 = x'.1 := by
  obtain ⟨l, r⟩ := y
  rcases l with l | l | ⟨q, h⟩ <;> rcases r with r | r | ⟨q', s⟩ | h' <;>
    simp only [sSet] at hx hx' <;> try simp at hx
  · split_ifs at hx hx' <;> simp at hx hx' <;>
      (obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, rfl⟩ := hx'; rfl)
  · split_ifs at hx hx' <;> simp at hx hx'
    rw [hx, hx']

/-- Adjacency carries the substitution. -/
lemma adj_of_ne {l : SEdge P M TP TQ} {r : SSlot P M TP TQ}
    (h : ssub (p := p) (l, r) ≠ 0) : sAdj P M TP TQ l r := by
  rcases l with x | x | ⟨q, hh⟩
  · rw [ssub_PP] at h
    split_ifs at h with h1
    · subst h1; exact Or.inl rfl
    · exact absurd rfl h
  · rw [ssub_QQ] at h
    split_ifs at h with h1
    · subst h1; exact Or.inl rfl
    · exact absurd rfl h
  · rcases r with y | y | ⟨q', s⟩ | h'
    · exact absurd (ssub_PQ_PP q hh y) h
    · exact absurd (ssub_PQ_QQ q hh y) h
    · rw [ssub_PQ_PQ] at h
      by_cases h1 : q' = q
      · exact h1
      · rw [if_neg h1] at h; exact absurd rfl h
    · rw [ssub_PQ_Ex] at h
      by_cases h1 : h' = hh
      · exact h1
      · rw [if_neg h1] at h; exact absurd rfl h

/-- What a route variable records. -/
lemma mem_sSet {l : SEdge P M TP TQ} {r : SSlot P M TP TQ} {x : P × Fin M} (hx : x ∈ sSet (l, r)) :
    ∃ q h, l = .inr (.inr (q, h)) ∧ x.1 = q ∧
      ((∃ s : Fin (M - 1), r = .inr (.inr (.inl (q, s))) ∧ s.val = h.val ∧ h < x.2) ∨
       (∃ s : Fin (M - 1), r = .inr (.inr (.inl (q, s))) ∧ s.val + 1 = h.val ∧ x.2 < h) ∨
       (r = .inr (.inr (.inr h)) ∧ x.2 = h)) := by
  rcases l with l | l | ⟨q, h⟩ <;> rcases r with r | r | ⟨q', s⟩ | h' <;>
    simp only [sSet] at hx <;> try simp at hx
  · refine ⟨q, h, rfl, ?_⟩
    split_ifs at hx with h1 h2 h3
    · subst h1
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact ⟨rfl, Or.inl ⟨s, rfl, h2, (mem_filter.mp hj).2⟩⟩
    · subst h1
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact ⟨rfl, Or.inr (Or.inl ⟨s, rfl, h3, (mem_filter.mp hj).2⟩)⟩
    · simp at hx
    · simp at hx
  · refine ⟨q, h, rfl, ?_⟩
    split_ifs at hx with h1
    · subst h1
      rw [mem_singleton.mp hx]
      exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · simp at hx

lemma ssub_sum {l : SEdge P M TP TQ} {r : SSlot P M TP TQ} (h : sOne (l, r) = false) :
    ssub (p := p) (l, r) = ∑ x ∈ sSet (l, r), X x := by
  simp [ssub, h]

lemma sOne_PQ (q : P) (h : Fin M) (r : SSlot P M TP TQ) : sOne (.inr (.inr (q, h)), r) = false := by
  rcases r with r | r | r | r <;> rfl

lemma sOne_at (l : SEdge P M TP TQ) (y : P × Fin (M - 1) ⊕ Fin M) :
    sOne (l, .inr (.inr y)) = false := by
  rcases l with l | l | l <;> rcases y with y | y <;> rfl

/-- Two route sets of one edge are exclusive across. -/
lemma sSet_left {l : SEdge P M TP TQ} {r r' : SSlot P M TP TQ} (hne : r ≠ r') {x x' : P × Fin M}
    (hx : x ∈ sSet (l, r)) (hx' : x' ∈ sSet (l, r')) : x ≠ x' ∧ (x.1 = x'.1 ∨ x.2 = x'.2) := by
  obtain ⟨q, h, rfl, h1, hr⟩ := mem_sSet hx
  obtain ⟨q2, h2, hl, h1', hr'⟩ := mem_sSet hx'
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  refine ⟨fun heq => hne ?_, Or.inl (h1.trans h1'.symm)⟩
  subst heq
  rcases hr with ⟨s, rfl, hs, hlt⟩ | ⟨s, rfl, hs, hlt⟩ | ⟨rfl, hx2⟩ <;>
    rcases hr' with ⟨s', rfl, hs', hlt'⟩ | ⟨s', rfl, hs', hlt'⟩ | ⟨rfl, hx2'⟩ <;>
    simp only [Fin.lt_def] at * <;>
    first
    | (congr 3; exact Fin.ext (by omega))
    | rfl
    | (exfalso; rw [hx2] at hlt; simp at hlt)
    | (exfalso; rw [hx2] at hlt'; simp at hlt')
    | (exfalso; omega)
    | (exfalso; rw [hx2'] at hlt; simp at hlt)
    | (rw [Fin.ext (show s.val = s'.val by omega)])

/-- Two route sets at one slot are exclusive across. -/
lemma sSet_right {l l' : SEdge P M TP TQ} {r : SSlot P M TP TQ} (hne : l ≠ l') {x x' : P × Fin M}
    (hx : x ∈ sSet (l, r)) (hx' : x' ∈ sSet (l', r)) : x ≠ x' ∧ (x.1 = x'.1 ∨ x.2 = x'.2) := by
  obtain ⟨q, h, rfl, h1, hr⟩ := mem_sSet hx
  obtain ⟨q2, h2, rfl, h1', hr'⟩ := mem_sSet hx'
  rcases hr with ⟨s, rfl, hs, hlt⟩ | ⟨s, rfl, hs, hlt⟩ | ⟨rfl, hx2⟩ <;>
    rcases hr' with ⟨s', hr2, hs', hlt'⟩ | ⟨s', hr2, hs', hlt'⟩ | ⟨hr2, hx2'⟩ <;>
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at hr2
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := hr2
       refine ⟨fun heq => hne ?_, Or.inl (h1.trans h1'.symm)⟩
       subst heq
       simp only [Fin.lt_def] at *
       first
       | rfl
       | rw [Fin.ext (show h.val = h2.val by omega)]
       | (exfalso; omega))
    | (subst hr2
       refine ⟨fun heq => hne ?_, Or.inr (hx2.trans hx2'.symm)⟩
       subst heq
       rw [← h1, h1'])

lemma sA_top (q : P) (h : Fin M) (hh : M - 1 ≤ h.val) : sA (p := p) q h = 0 := by
  refine sum_eq_zero fun j hj => absurd (mem_filter.mp hj).2 ?_
  have := j.isLt; rw [Fin.lt_def]; omega

lemma sB_bot (q : P) (h : Fin M) (hh : h.val = 0) : sB (p := p) q h = 0 := by
  refine sum_eq_zero fun j hj => absurd (mem_filter.mp hj).2 ?_
  rw [Fin.lt_def]; omega

/-- A row splits at `h`. -/
lemma row_split (q : P) (h : Fin M) :
    ∑ j, (X (q, j) : MvPolynomial (P × Fin M) (ZMod p)) = sA q h + X (q, h) + sB q h := by
  have e : ∀ j : Fin M, (X (q, j) : MvPolynomial (P × Fin M) (ZMod p)) =
      ((if h < j then X (q, j) else 0) + (if j = h then X (q, j) else 0)) +
        (if j < h then X (q, j) else 0) := fun j => by
    rcases lt_trichotomy j h with hj | rfl | hj
    · simp [hj, hj.ne, not_lt.mpr hj.le]
    · simp
    · simp [hj, hj.ne', not_lt.mpr hj.le]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, sA, sB, sum_filter,
    sum_filter, Fintype.sum_ite_eq']

/-- A row splits at the slot `s` (between `s` and `s+1`). -/
lemma row_split' (q : P) (s : Fin (M - 1)) :
    ∑ j, (X (q, j) : MvPolynomial (P × Fin M) (ZMod p)) =
      sA q ⟨s.val, by omega⟩ + sB q ⟨s.val + 1, by omega⟩ := by
  have e : ∀ j : Fin M, (X (q, j) : MvPolynomial (P × Fin M) (ZMod p)) =
      (if (⟨s.val, by omega⟩ : Fin M) < j then X (q, j) else 0) +
        (if j < ⟨s.val + 1, by omega⟩ then X (q, j) else 0) := fun j => by
    by_cases hj : s.val < j.val
    · rw [if_pos (Fin.lt_def.mpr hj), if_neg (by rw [Fin.lt_def]; simp only; omega), add_zero]
    · rw [if_neg (by rw [Fin.lt_def]; simp only; omega),
        if_pos (by rw [Fin.lt_def]; simp only; omega), zero_add]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sA, sB, sum_filter, sum_filter]

lemma sum_gap_eq {R : Type*} [AddCommMonoid R] (a : R) (h : Fin M) (ha : M - 1 ≤ h.val → a = 0) :
    ∑ s : Fin (M - 1), (if s.val = h.val then a else 0) = a := by
  by_cases hh : h.val < M - 1
  · rw [Fintype.sum_eq_single ⟨h.val, hh⟩ fun s hs => if_neg fun e => hs (Fin.ext e)]
    simp
  · rw [ha (by omega)]; simp

lemma sum_gap_succ {R : Type*} [AddCommMonoid R] (b : R) (h : Fin M) (hb : h.val = 0 → b = 0) :
    ∑ s : Fin (M - 1), (if s.val + 1 = h.val then b else 0) = b := by
  by_cases hh : 0 < h.val
  · rw [Fintype.sum_eq_single ⟨h.val - 1, by omega⟩ fun s hs =>
      if_neg fun e => hs (Fin.ext (by simp only; omega))]
    simp only; rw [if_pos (by omega)]
  · rw [hb (by omega)]; simp

variable {D : ℕ} (E : OEval p P (Fin M) D)

lemma score_tl (l : SEdge P M TP TQ) :
    Killed E.A ((∑ r ∈ univ.filter (sAdj P M TP TQ l), ssub (l, r)) - 1) := by
  rw [sum_filter_of_ne fun r _ hr => adj_of_ne hr]
  rcases l with x | x | ⟨q, h⟩
  · simp only [ssub_PP, Fintype.sum_ite_eq', sub_self]; exact killed_zero
  · simp only [ssub_QQ, Fintype.sum_ite_eq', sub_self]; exact killed_zero
  · have : ∑ r, ssub (p := p) (TP := TP) (TQ := TQ) (.inr (.inr (q, h)), r) =
        ∑ j, X (q, j) := by
      simp only [Fintype.sum_sum_type, ssub_PQ_PP, ssub_PQ_QQ, ssub_PQ_Ex, sum_const_zero,
        zero_add, Fintype.sum_ite_eq', Fintype.sum_prod_type, ssub_PQ_PQ]
      rw [Fintype.sum_eq_single q fun q' hq' => by simp [hq']]
      simp only [if_true]
      have e : ∀ s : Fin (M - 1), (if s.val = h.val then sA (p := p) q h
          else if s.val + 1 = h.val then sB q h else 0) =
          (if s.val = h.val then sA q h else 0) + (if s.val + 1 = h.val then sB q h else 0) :=
        fun s => by
          by_cases h1 : s.val = h.val
          · rw [if_pos h1, if_pos h1, if_neg (by omega), add_zero]
          · rw [if_neg h1, if_neg h1, zero_add]
      rw [sum_congr rfl fun s _ => e s, sum_add_distrib,
        sum_gap_eq _ h (sA_top q h), sum_gap_succ _ h (sB_bot q h), row_split q h]
      ring
    rw [this]; exact E.total q

lemma score_tr (r : SSlot P M TP TQ) :
    Killed E.A ((∑ l ∈ univ.filter (sAdj P M TP TQ · r), ssub (l, r)) - 1) := by
  rw [sum_filter_of_ne fun l _ hl => adj_of_ne hl]
  rcases r with y | y | ⟨q', s⟩ | h'
  · simp only [ssub_atPP, Fintype.sum_ite_eq', sub_self]; exact killed_zero
  · simp only [ssub_atQQ, Fintype.sum_ite_eq', sub_self]; exact killed_zero
  · have : ∑ l, ssub (p := p) (l, (.inr (.inr (.inl (q', s))) : SSlot P M TP TQ)) =
        ∑ j, X (q', j) := by
      simp only [Fintype.sum_sum_type, ssub_PP, ssub_QQ, Sum.inr.injEq, reduceCtorEq, if_false,
        sum_const_zero, zero_add, Fintype.sum_prod_type, ssub_PQ_PQ, Finset.sum_ite_eq,
        Finset.sum_ite_eq', mem_univ, if_true]
      rw [Fintype.sum_eq_single q' fun q hq => by simp [Ne.symm hq], row_split' q' s]
      simp only [if_true]
      rw [Fintype.sum_eq_add (⟨s.val, by omega⟩ : Fin M) ⟨s.val + 1, by omega⟩
        (by simp [Fin.ext_iff]) fun j hj => ?_]
      · simp
      · rw [if_neg fun e => hj.1 (Fin.ext e.symm),
          if_neg fun e => hj.2 (Fin.ext (by simp only; omega))]
    rw [this]; exact E.total q'
  · have : ∑ l, ssub (p := p) (l, (.inr (.inr (.inr h')) : SSlot P M TP TQ)) =
        ∑ q, X (q, h') := by
      simp only [Fintype.sum_sum_type, ssub_PP, ssub_QQ, Sum.inr.injEq, reduceCtorEq, if_false,
        sum_const_zero, zero_add, Fintype.sum_prod_type, ssub_PQ_Ex, Finset.sum_ite_eq,
        Finset.sum_ite_eq', mem_univ, if_true]
    rw [this]; exact E.onto h'

lemma score_el (l : SEdge P M TP TQ) (r r' : SSlot P M TP TQ) (hne : r ≠ r') :
    Killed E.A (ssub (l, r) * ssub (l, r')) := by
  rcases l with x | x | ⟨q, h⟩
  · rw [ssub_PP, ssub_PP]
    split_ifs with h1 h2 <;> (try simp only [mul_zero, zero_mul]) <;> (try exact killed_zero)
    exact absurd (h1.trans h2.symm) hne
  · rw [ssub_QQ, ssub_QQ]
    split_ifs with h1 h2 <;> (try simp only [mul_zero, zero_mul]) <;> (try exact killed_zero)
    exact absurd (h1.trans h2.symm) hne
  · rw [ssub_sum (sOne_PQ q h r), ssub_sum (sOne_PQ q h r')]
    exact E.killed_sum_mul_sum fun x hx x' hx' => sSet_left hne hx hx'

lemma score_er (l l' : SEdge P M TP TQ) (r : SSlot P M TP TQ) (hne : l ≠ l') :
    Killed E.A (ssub (l, r) * ssub (l', r)) := by
  rcases r with y | y | y
  · rw [ssub_atPP, ssub_atPP]
    split_ifs with h1 h2 <;> (try simp only [mul_zero, zero_mul]) <;> (try exact killed_zero)
    exact absurd (h1.trans h2.symm) hne
  · rw [ssub_atQQ, ssub_atQQ]
    split_ifs with h1 h2 <;> (try simp only [mul_zero, zero_mul]) <;> (try exact killed_zero)
    exact absurd (h1.trans h2.symm) hne
  · rw [ssub_sum (sOne_at l y), ssub_sum (sOne_at l' y)]
    exact E.killed_sum_mul_sum fun x hx x' hx' => sSet_right hne hx hx'

/-- **Lemma SC.**  An evaluation of onto functional pigeonhole `P → Fin M` gives a Definition W
evaluation of the score formula `Score P M TP TQ`, with the same `V`, `U` and degree. -/
def OEval.score (hD : 2 ≤ D) : WEval p (Score P M TP TQ) D :=
  E.toFEval.toWEval.gonto hD (sAdj P M TP TQ) sSet sOne
    (fun _ x hx x' hx' hne => E.killed_pair hne (Or.inl (sSet_fst hx hx')))
    ssub (fun _ => rfl) (score_tl E) (score_tr E)
    (fun l r r' hne _ _ => score_el E l r r' hne) (fun l l' r hne _ _ => score_er E l l' r hne)

end Subst

-- Legacy alternate theorem omitted from the endpoint-specific independent port.
















end TheoremP
