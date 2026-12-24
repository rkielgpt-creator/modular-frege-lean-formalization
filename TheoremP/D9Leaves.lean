module

public import TheoremP.D9Valid
public import TheoremP.D9Join

@[expose] public section

/-!
# Outcome-weighted leaf sums and the leaf-product facts (port items 3 and 6)

HELD (H10). Second Lean seat, P vs NP team. This file builds on `D9Trunc.lean` and
`D9Stage.lean` (companion reader) and does not edit them.

* `wlsum q w acc t`: the leaf sum of a `TTree` with leaf weight `w : α → ZMod p` (a leaf `a`
  contributes `w a · acc`). `wlsum_one`: weight `1` is `lsum`. `wlsum_add`, `wlsum_smul`,
  `wlsum_sum`: linear in the weight.
* `outcome_partition`: for the stage tree's leaf labels, the success, failure and remaining
  (cutoff, exhausted, discarded) leaf sums add up to `lsum`.
* `eval_wlsum`: with no truncation (`q = id`) the value of `wlsum` at a point `u` is
  `acc(u) · val u w t`, where `val` follows the tree.
* `val_mul_zero`, `wlsum_mul_zero`: **leaf products**. At a Boolean point that is a matching
  (two edges with value `1` never share a vertex), the untruncated leaf sums of two weights with
  `w a · w' a = 0` for every `a` multiply to `0`. In particular success × failure vanishes
  (`success_mul_failure`), and two different success indices are orthogonal
  (`success_mul_success`).

What this does not do: transfer the products to the truncated tree. That needs a weighted form of
`trunc_identity` (`wlsum q ≡ wlsum id` at the cuts, from the `AtCuts` tail equations) and the
matching axioms of the board, to pass from matching points to `ZeroAt`.
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege

variable {m n p : ℕ} [Fact p.Prime] {α : Type}

/-- **Outcome-weighted leaf sum.** -/
def wlsum (q : Poly p (E m n) → Poly p (E m n)) (w : α → ZMod p) :
    Poly p (E m n) → TTree m n α → Poly p (E m n)
  | acc, .leaf a => C (w a) * acc
  | _, .dead => 0
  | acc, .test e t0 t1 => wlsum q w ((1 - X e) * acc) t0 + wlsum q w (X e * acc) t1
  | acc, .star v c => ∑ e ∈ edgesAt v, wlsum q w (X e * acc) (c e)
  | acc, .force e t => wlsum q w (X e * acc) t
  | acc, .absent e t => wlsum q w ((1 - X e) * acc) t
  | acc, .cut t => wlsum q w (q acc) t

variable (q : Poly p (E m n) → Poly p (E m n))

lemma wlsum_one (t : TTree m n α) :
    ∀ acc, wlsum q (fun _ => 1) acc t = TTree.lsum q acc t := by
  induction t with
  | leaf a => intro acc; simp [wlsum, TTree.lsum]
  | dead => intro acc; simp [wlsum, TTree.lsum]
  | test e t0 t1 ih0 ih1 => intro acc; simp only [wlsum, TTree.lsum, ih0, ih1]
  | star v c ih => intro acc; simp only [wlsum, TTree.lsum, ih]
  | force e t ih => intro acc; simp only [wlsum, TTree.lsum, ih]
  | absent e t ih => intro acc; simp only [wlsum, TTree.lsum, ih]
  | cut t ih => intro acc; simp only [wlsum, TTree.lsum, ih]

lemma wlsum_add (w w' : α → ZMod p) (t : TTree m n α) :
    ∀ acc, wlsum q (w + w') acc t = wlsum q w acc t + wlsum q w' acc t := by
  induction t with
  | leaf a => intro acc; simp only [wlsum, Pi.add_apply, map_add]; ring
  | dead => intro acc; simp [wlsum]
  | test e t0 t1 ih0 ih1 => intro acc; simp only [wlsum, ih0, ih1]; ring
  | star v c ih => intro acc; simp only [wlsum, ih, sum_add_distrib]
  | force e t ih => intro acc; simp only [wlsum, ih]
  | absent e t ih => intro acc; simp only [wlsum, ih]
  | cut t ih => intro acc; simp only [wlsum, ih]

lemma wlsum_zero (t : TTree m n α) : ∀ acc, wlsum q (fun _ => (0 : ZMod p)) acc t = 0 := by
  induction t with
  | leaf a => intro acc; simp [wlsum]
  | dead => intro acc; simp [wlsum]
  | test e t0 t1 ih0 ih1 => intro acc; simp only [wlsum, ih0, ih1, add_zero]
  | star v c ih => intro acc; simp only [wlsum, ih, sum_const_zero]
  | force e t ih => intro acc; simp only [wlsum, ih]
  | absent e t ih => intro acc; simp only [wlsum, ih]
  | cut t ih => intro acc; simp only [wlsum, ih]

lemma wlsum_sum {κ : Type} (s : Finset κ) (w : κ → α → ZMod p) (t : TTree m n α) (acc) :
    wlsum q (fun a => ∑ i ∈ s, w i a) acc t = ∑ i ∈ s, wlsum q (w i) acc t := by
  induction s using Finset.induction_on with
  | empty => simpa using wlsum_zero q t acc
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [show (fun a => w i a + ∑ j ∈ s, w j a) = w i + fun a => ∑ j ∈ s, w j a from rfl,
      wlsum_add, ih]

/-! ## The stage tree's outcomes -/

open Stage in
/-- Indicator weights of the kinds of leaf, on outcomes. -/
def succW (j : ℕ) : Outcome → ZMod p
  | .success i => if i = j then 1 else 0
  | _ => 0

open Stage in
def failW : Outcome → ZMod p
  | .failure => 1
  | _ => 0

open Stage in
def otherW (N : ℕ) : Outcome → ZMod p
  | .success i => if N ≤ i then 1 else 0
  | .failure => 0
  | _ => 1

/-- The same weights on the stage tree's leaf labels (`Outcome × State`). -/
def isSuccess (j : ℕ) (a : Stage.Label m n) : ZMod p := succW j a.1
def isFailure (a : Stage.Label m n) : ZMod p := failW a.1
def isOther (N : ℕ) (a : Stage.Label m n) : ZMod p := otherW N a.1

open Stage in
/-- **Partition of the leaves.** The success leaf sums for indices `< N`, the failure leaf sum
and the rest (cutoff, exhausted, success index `≥ N`; for the stage tree take `N` the family's
length, so only cutoff, exhausted and discarded remain) add up to `lsum`. -/
theorem outcome_partition (N : ℕ) (t : TTree m n (Label m n)) (acc) :
    ∑ j ∈ range N, wlsum q (isSuccess (p := p) j) acc t + wlsum q isFailure acc t +
      wlsum q (isOther N) acc t = TTree.lsum q acc t := by
  rw [← wlsum_sum, ← wlsum_add, ← wlsum_add, ← wlsum_one]
  congr 1
  funext a
  obtain ⟨o, st⟩ := a
  cases o with
  | success i =>
    by_cases hi : N ≤ i
    · simp [isSuccess, isFailure, isOther, succW, failW, otherW, hi]
    · have hm : i ∈ range N := mem_range.2 (by omega)
      simp [isSuccess, isFailure, isOther, succW, failW, otherW, hi, hm]
  | _ => simp [isSuccess, isFailure, isOther, succW, failW, otherW]

/-! ## Values at a point, untruncated -/

/-- The tree's value at a point `u`, with leaf weight `w` (no truncation). -/
def val (u : E m n → ZMod p) (w : α → ZMod p) : TTree m n α → ZMod p
  | .leaf a => w a
  | .dead => 0
  | .test e t0 t1 => (1 - u e) * val u w t0 + u e * val u w t1
  | .star v c => ∑ e ∈ edgesAt v, u e * val u w (c e)
  | .force e t => u e * val u w t
  | .absent e t => (1 - u e) * val u w t
  | .cut t => val u w t

/-- With no truncation, `wlsum` evaluates to `acc(u) · val`. -/
theorem eval_wlsum (u : E m n → ZMod p) (w : α → ZMod p) (t : TTree m n α) :
    ∀ acc, eval u (wlsum id w acc t) = eval u acc * val u w t := by
  induction t with
  | leaf a => intro acc; simp [wlsum, val]; ring
  | dead => intro acc; simp [wlsum, val]
  | test e t0 t1 ih0 ih1 =>
    intro acc; simp only [wlsum, val, map_add, ih0, ih1, map_mul, map_sub, map_one, eval_X]; ring
  | star v c ih =>
    intro acc
    simp only [wlsum, val, map_sum, ih, map_mul, eval_X, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  | force e t ih => intro acc; simp only [wlsum, val, ih, map_mul, eval_X]; ring
  | absent e t ih =>
    intro acc; simp only [wlsum, val, ih, map_mul, map_sub, map_one, eval_X]; ring
  | cut t ih => intro acc; simp only [wlsum, val, ih, id]

/-- A Boolean point that is a matching: two different edges with value `1` share no vertex. -/
def MatchPt (u : E m n → ZMod p) : Prop :=
  (∀ e, u e = 0 ∨ u e = 1) ∧ ∀ e f, e ≠ f → u e = 1 → u f = 1 → ∀ v, At v e → ¬ At v f

/-- **Leaf products, at a point.** -/
theorem val_mul_zero {u : E m n → ZMod p} (hu : MatchPt u) {w w' : α → ZMod p}
    (hw : ∀ a, w a * w' a = 0) (t : TTree m n α) : val u w t * val u w' t = 0 := by
  induction t with
  | leaf a => exact hw a
  | dead => simp [val]
  | test e t0 t1 ih0 ih1 =>
    simp only [val]
    rcases hu.1 e with h | h <;> rw [h]
    · simpa using ih0
    · simpa using ih1
  | star v c ih =>
    simp only [val, sum_mul_sum]
    refine sum_eq_zero fun e he => sum_eq_zero fun f hf => ?_
    by_cases hef : e = f
    · subst hef
      rw [show u e * val u w (c e) * (u e * val u w' (c e)) =
        u e * u e * (val u w (c e) * val u w' (c e)) by ring, ih e, mul_zero]
    · rcases hu.1 e with h | h
      · rw [h]; ring
      rcases hu.1 f with h' | h'
      · rw [h']; ring
      exact absurd ((mem_filter.1 hf).2) (hu.2 e f hef h h' v (mem_filter.1 he).2)
  | force e t ih =>
    simp only [val]
    rw [show u e * val u w t * (u e * val u w' t) = u e * u e * (val u w t * val u w' t) by ring,
      ih, mul_zero]
  | absent e t ih =>
    simp only [val]
    rw [show (1 - u e) * val u w t * ((1 - u e) * val u w' t) =
      (1 - u e) * (1 - u e) * (val u w t * val u w' t) by ring, ih, mul_zero]
  | cut t ih => exact ih

/-- **Leaf products, untruncated polynomials.** At every Boolean matching point, the leaf sums
for two weights with disjoint support multiply to `0`, whatever the incoming values. -/
theorem wlsum_mul_zero {u : E m n → ZMod p} (hu : MatchPt u) {w w' : α → ZMod p}
    (hw : ∀ a, w a * w' a = 0) (t : TTree m n α) (acc acc' : Poly p (E m n)) :
    eval u (wlsum id w acc t * wlsum id w' acc' t) = 0 := by
  rw [map_mul, eval_wlsum, eval_wlsum]
  rw [show eval u acc * val u w t * (eval u acc' * val u w' t) =
    eval u acc * eval u acc' * (val u w t * val u w' t) by ring, val_mul_zero hu hw, mul_zero]

open Stage in
/-- Success × failure vanishes at Boolean matching points (untruncated). -/
theorem success_mul_failure {u : E m n → ZMod p} (hu : MatchPt u) (j : ℕ)
    (t : TTree m n (Stage.Label m n)) (acc acc') :
    eval u (wlsum id (isSuccess j) acc t * wlsum id isFailure acc' t) = 0 :=
  wlsum_mul_zero hu (fun a => by
    obtain ⟨o, st⟩ := a; cases o <;> simp [isSuccess, isFailure, succW, failW]) t acc acc'

open Stage in
/-- Different success indices are orthogonal at Boolean matching points (untruncated). -/
theorem success_mul_success {u : E m n → ZMod p} (hu : MatchPt u) {i j : ℕ} (hij : i ≠ j)
    (t : TTree m n (Stage.Label m n)) (acc acc') :
    eval u (wlsum id (isSuccess i) acc t * wlsum id (isSuccess (p := p) j) acc' t) = 0 :=
  wlsum_mul_zero hu (fun a => by
    obtain ⟨o, st⟩ := a
    cases o with
    | success k =>
      simp only [isSuccess, succW]
      by_cases h : k = i
      · subst h; simp [hij]
      · simp [h]
    | _ => simp [isSuccess, succW]) t acc acc'

/-! ## Leaf-wise vanishing and the odd side from the tree -/

section Vanish
open Graded Graded.LocalGate
variable {σ V : Type} [AddCommGroup V] [Module (ZMod p) V] {S : System p σ V} {v : V}
  (x : E m n → σ)

/-- A property of every leaf, at the value accumulated along its path (cuts apply `q`). -/
def AtLeaves (Q : α → Poly p (E m n) → Prop) : Poly p (E m n) → TTree m n α → Prop
  | acc, .leaf a => Q a acc
  | _, .dead => True
  | acc, .test e t0 t1 => AtLeaves Q ((1 - X e) * acc) t0 ∧ AtLeaves Q (X e * acc) t1
  | acc, .star w c => ∀ e ∈ edgesAt w, AtLeaves Q (X e * acc) (c e)
  | acc, .force e t => AtLeaves Q (X e * acc) t
  | acc, .absent e t => AtLeaves Q ((1 - X e) * acc) t
  | acc, .cut t => AtLeaves Q (q acc) t

/-- **Leaf-wise vanishing.** If `f · acc_leaf ≡_j 0` at every leaf of non-zero weight, then
`f · wlsum ≡_j 0`. No degree is charged: `wlsum` is a sum of weighted leaf values. -/
theorem wlsum_zeroAt {f : Poly p σ} {j : ℕ} (w : α → ZMod p) (t : TTree m n α) :
    ∀ acc, AtLeaves q (fun a P => w a = 0 ∨ ZeroAt S v j (f * rename x P)) acc t →
      ZeroAt S v j (f * rename x (wlsum q w acc t)) := by
  induction t with
  | leaf a =>
    intro acc h
    rcases h with h | h
    · simp [wlsum, h, ZeroAt]
    · simp only [wlsum, map_mul, algHom_C]
      rw [show f * (algebraMap (ZMod p) (MvPolynomial σ (ZMod p)) (w a) * rename x acc) =
        C (w a) * (f * rename x acc) by rw [algebraMap_eq]; ring]
      exact h.left (totalDegree_C _).le (by omega)
  | dead => intro acc _; simp [wlsum, ZeroAt]
  | test e t0 t1 ih0 ih1 =>
    intro acc h
    simp only [wlsum, map_add, mul_add]
    exact (ih0 _ h.1).add (ih1 _ h.2)
  | star w c ih =>
    intro acc h
    simp only [wlsum, map_sum, mul_sum]
    exact ZeroAt.sum fun e he => ih e _ (h e he)
  | force e t ih => intro acc h; exact ih _ h
  | absent e t ih => intro acc h; exact ih _ h
  | cut t ih => intro acc h; exact ih _ h

open Stage in
/-- The prefix polynomials of the stage tree: success leaves of index `< i`. -/
def prefixY (acc₀ : Poly p (E m n)) (t : TTree m n (Stage.Label m n)) (i : ℕ) : Poly p σ :=
  rename x (∑ j ∈ range i, wlsum q (isSuccess (p := p) j) acc₀ t)

open Stage in
/-- **The odd side from the tree.** For odd children `B 0, …, B (N−1)` (term `i` of the family
is child `i`), the prefix polynomials of a tree satisfy `prefix_join`, hence a join law at
`4μ`, given:
* `deg`: each success-`i` leaf sum has degree `≤ μ` (the degree bound at the cuts);
* `succ`: at a success-`i` leaf, `acc · (1 − B i) ≡ 0` (term `i` is decided there);
* `fail`: at a failure leaf, and at a cutoff or exhausted leaf, `acc · B i ≡ 0`;
* `tot`: `(1 − lsum) · B i ≡ 0` (from `trunc_identity`, the root value being `1`). -/
theorem tree_join (acc₀ : Poly p (E m n)) (t : TTree m n (Stage.Label m n)) {N μ : ℕ}
    {B : ℕ → Poly p σ}
    (deg : ∀ i ∈ range N, (rename x (wlsum q (isSuccess (p := p) i) acc₀ t)).totalDegree ≤ μ)
    (succ : ∀ i ∈ range N, AtLeaves q (fun a P => isSuccess (p := p) i a = 0 ∨
      ZeroAt S v (4*μ) ((1 - B i) * rename x P)) acc₀ t)
    (fail : ∀ i ∈ range N, AtLeaves q (fun a P => isFailure (p := p) a = 0 ∨
      ZeroAt S v (4*μ) (B i * rename x P)) acc₀ t)
    (rest : ∀ i ∈ range N, AtLeaves q (fun a P => isOther (p := p) N a = 0 ∨
      ZeroAt S v (4*μ) (B i * rename x P)) acc₀ t)
    (tot : ∀ i ∈ range N, ZeroAt S v (4*μ) (B i * (1 - rename x (TTree.lsum q acc₀ t)))) :
    JoinLaw S (4*μ) (range N) B (prefixY q x acc₀ t N) v := by
  have hd : ∀ i, prefixY q x acc₀ t (i+1) - prefixY q x acc₀ t i =
      rename x (wlsum q (isSuccess (p := p) i) acc₀ t) := by
    intro i; simp only [prefixY, sum_range_succ, map_add]; ring
  refine D9.prefix_join (prefixY q x acc₀ t) (by simp [prefixY]) ?_ ?_ ?_
  · intro i hi; rw [hd]; exact deg i hi
  · intro i hi
    have hpart := outcome_partition q N t acc₀
    have e : 1 - prefixY q x acc₀ t N = (1 - rename x (TTree.lsum q acc₀ t)) +
        rename x (wlsum q isFailure acc₀ t) + rename x (wlsum q (isOther N) acc₀ t) := by
      rw [← hpart]; simp only [prefixY, map_add]; ring
    rw [e, show ((1 - rename x (TTree.lsum q acc₀ t)) + rename x (wlsum q isFailure acc₀ t) +
        rename x (wlsum q (isOther N) acc₀ t)) * B i = B i * (1 - rename x (TTree.lsum q acc₀ t)) +
        B i * rename x (wlsum q isFailure acc₀ t) + B i * rename x (wlsum q (isOther N) acc₀ t)
        by ring]
    exact ((tot i hi).add (wlsum_zeroAt q x _ t acc₀ (fail i hi))).add
      (wlsum_zeroAt q x _ t acc₀ (rest i hi))
  · intro i hi
    rw [hd, show rename x (wlsum q (isSuccess (p := p) i) acc₀ t) * (1 - B i) =
        (1 - B i) * rename x (wlsum q (isSuccess (p := p) i) acc₀ t) by ring]
    exact wlsum_zeroAt q x _ t acc₀ (succ i hi)

end Vanish

/-! ## Cutoff leaves vanish exactly -/

/-- **Cutoff leaves.** A value above a discovered matching `P` with `|P| ≥ k` is killed by the
matching cut: `mcut k acc = 0` exactly (every surviving monomial would contain `P`). With
`Stage.above_mcut` this is input 3 of `tree_join` at the cutoff leaves, at every level. -/
theorem mcut_above_zero {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Stage.Above P acc)
    {k : ℕ} (hk : k ≤ P.card) : TTree.mcut k acc = 0 := by
  rw [TTree.mcut, trunc]
  refine sum_eq_zero fun T hT => ?_
  obtain ⟨hTm, hTk⟩ := (mem_filter.1 hT).2
  by_cases hw : wt (table acc) T = 0
  · rw [hw, map_zero, zero_mul]
  · exfalso
    obtain ⟨U, hU, hne⟩ := wt_witness hw
    by_cases hPU : P ⊆ U
    · have := card_le_card (hPU.trans hU); omega
    · exact hne (h U (hTm.mono hU) hPU)

/-- The cutoff leaf condition of `tree_join` in the form it takes there: zero at any level. -/
theorem cutoff_leaf {σ V : Type} [AddCommGroup V] [Module (ZMod p) V] {S : Graded.System p σ V}
    {v : V} (x : E m n → σ) {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Stage.Above P acc)
    {k j : ℕ} (hk : k ≤ P.card) (f : Poly p σ) :
    Graded.ZeroAt S v j (f * rename x (TTree.mcut k acc)) := by
  rw [mcut_above_zero h hk, map_zero, mul_zero]
  simp [Graded.ZeroAt]

/-! ## The leaf invariant of the stage tree -/

lemma AtLeaves.mono {Q Q' : α → Poly p (E m n) → Prop} (hQ : ∀ a P, Q a P → Q' a P)
    (t : TTree m n α) : ∀ acc, AtLeaves q Q acc t → AtLeaves q Q' acc t := by
  induction t with
  | leaf a => intro acc h; exact hQ _ _ h
  | dead => intro _ _; trivial
  | test e t0 t1 ih0 ih1 => intro acc h; exact ⟨ih0 _ h.1, ih1 _ h.2⟩
  | star w c ih => intro acc h e he; exact ih e _ (h e he)
  | force e t ih => intro acc h; exact ih _ h
  | absent e t ih => intro acc h; exact ih _ h
  | cut t ih => intro acc h; exact ih _ h

section Inv
open Stage
variable (Eset U : Finset (E m n)) (k : ℕ)

/-- **The leaf invariant**: the leaf value lies above the leaf's discovered matching, and a
cutoff leaf has value `0` exactly. -/
def Inv (a : Label m n) (acc : Poly p (E m n)) : Prop :=
  Above a.2.P acc ∧ (a.1 = .cutoff → acc = 0)

/-- Continuations that keep the invariant. -/
def KGood (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), Above st.P acc → AtLeaves (TTree.mcut k) (Inv (p := p)) acc (K st)

lemma commit_inv {K : State m n → TTree m n (Label m n)} (hK : KGood (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), Above st.P acc →
      AtLeaves (TTree.mcut k) (Inv (p := p)) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    intro st acc h
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st acc h
    · simp only [commit, he, ite_false]
      refine ih _ _ ?_; exact above_mul_X h e

lemma starBlock_inv {K : State m n → TTree m n (Label m n)} (hK : KGood (p := p) k K)
    (isSat : Bool) : ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)), Above st.P acc →
      AtLeaves (TTree.mcut k) (Inv (p := p)) acc (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st acc h; exact hK st acc h
  | cons w ws ih =>
    intro st acc h
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      intro e _
      dsimp only
      split_ifs
      all_goals first
        | trivial
        | exact ⟨above_mcut (above_mul_X h e) k, fun h' => by cases h'⟩
        | (refine ih _ _ ?_; exact above_mul_X h e)
    · simp only [starBlock, hf, ite_false]; exact ih st acc h

lemma testBlock_inv {K : State m n → TTree m n (Label m n)} (hK : KGood (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), Above st.P acc →
      AtLeaves (TTree.mcut k) (Inv (p := p)) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), Above st'.P acc' →
        AtLeaves (TTree.mcut k) (Inv (p := p)) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h'
      show AtLeaves (TTree.mcut k) (Inv (p := p)) (TTree.mcut k acc') _
      split_ifs with hk
      · exact ⟨above_mcut h' k, fun _ => Leaves.mcut_above_zero h' hk⟩
      · refine ih _ _ ?_; exact above_mcut h' k
    intro st acc h
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st acc h
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc)
        (above_mul_X h e)
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (above_mul_sub h e)
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (above_mul_sub h e), hnext { st with P := insert e st.P, log := .present e :: st.log }
        (X e * acc) (above_mul_X h e)⟩

lemma endBlock_inv {K : State m n → TTree m n (Label m n)} (hK : KGood (p := p) k K) :
    KGood (p := p) k (endBlock k K) := by
  intro st acc h
  unfold endBlock
  dsimp only
  show AtLeaves (TTree.mcut k) (Inv (p := p)) (TTree.mcut k acc) _
  split_ifs with hk
  · exact ⟨above_mcut h k, fun _ => Leaves.mcut_above_zero h hk⟩
  · exact hK _ _ (above_mcut h k)

lemma tree_inv (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KGood (p := p) k (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h
    simp only [tree]
    show AtLeaves (TTree.mcut k) (Inv (p := p)) (TTree.mcut k acc) _
    refine ⟨above_mcut h k, fun hc => ?_⟩
    by_cases hk : k ≤ st.P.card
    · exact Leaves.mcut_above_zero h hk
    · simp [hk] at hc
  | succ fuel ih =>
    intro st acc h
    simp only [tree]
    refine starBlock_inv Eset k (endBlock_inv k ?_) true _ st acc h
    intro st1 acc1 h1
    beta_reduce
    split
    · exact ⟨above_mcut h1 k, fun hc => by cases hc⟩
    · refine commit_inv k (endBlock_inv k ?_) _ _ _ h1
      intro st2 acc2 h2
      refine starBlock_inv Eset k (endBlock_inv k ?_) false _ st2 acc2 h2
      intro st3 acc3 h3
      refine testBlock_inv Eset k (endBlock_inv k ?_) _ st3 acc3 h3
      intro st4 acc4 h4
      beta_reduce
      split_ifs
      · exact ⟨above_mcut h4 k, fun hc => by cases hc⟩
      · exact ih _ _ h4

/-- **The stage tree keeps the invariant**: at every leaf of `root`, under the matching cut,
the value lies above the leaf's `P`, and cutoff leaves have value exactly `0`. -/
theorem root_inv (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (Inv (p := p)) (1 : Poly p (E m n)) (root Eset U k family query sat) :=
  tree_inv Eset U k family query sat (k+1) _ 1 above_one

/-- Input 3 of `tree_join` at the cutoff leaves of `root`, at every level. -/
theorem root_cutoff {σ V : Type} [AddCommGroup V] [Module (ZMod p) V] {S : Graded.System p σ V}
    {v : V} (x : E m n → σ) {j : ℕ} (f : Poly p σ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun (a : Label m n) P => a.1 = .cutoff →
      Graded.ZeroAt S v j (f * rename x P)) (1 : Poly p (E m n))
      (root Eset U k family query sat) :=
  AtLeaves.mono _ (fun a P h hc => by rw [h.2 hc, map_zero, mul_zero]; simp [Graded.ZeroAt]) _ _
    (root_inv Eset U k family query sat)

end Inv

/-! ## H6, the covering half: exact at success leaves -/

section Cover
open Stage

lemma at_unique {M : Finset (E m n)} (hM : IsMatching M) {w : Vtx m n} {e f : E m n}
    (he : e ∈ M) (hf : f ∈ M) (hwe : At w e) (hwf : At w f) : e = f := by
  have key := hM e he f hf
  cases w with
  | inl v =>
    simp only [At] at hwe hwf
    exact Prod.ext (hwe.trans hwf.symm) (key.1 (hwe.trans hwf.symm))
  | inr c =>
    simp only [At] at hwe hwf
    exact Prod.ext (key.2 (hwe.trans hwf.symm)) (hwe.trans hwf.symm)

/-- **Covering half of H6, exact.** If `acc` lies above `P`, the allowed edges at each vertex
`w` of `H` lie at `w`, and `P` covers every vertex of `H` by an allowed edge, then
`acc · (1 − allowedProd A H)` vanishes on every matching. -/
theorem cover_exact {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc)
    {H : Finset (Vtx m n)} {A : Vtx m n → Finset (E m n)} (hA : ∀ w ∈ H, ∀ e ∈ A w, At w e)
    (hcov : ∀ w ∈ H, ∃ e ∈ P, At w e ∧ e ∈ A w) :
    ∀ M, IsMatching M → table (acc * (1 - Mobius.allowedProd A H)) M = 0 := by
  intro M hM
  by_cases hPM : P ⊆ M
  · have h1 : table (Mobius.allowedProd (p := p) A H) M = 1 := by
      rw [table, Mobius.allowedProd, map_prod]
      refine prod_eq_one fun w hw => ?_
      obtain ⟨e₀, he₀, hw₀, hA₀⟩ := hcov w hw
      rw [substar, map_sum, sum_eq_single e₀]
      · rw [eval_X, point]; simp [hPM he₀]
      · intro e he hne
        rw [eval_X, point]
        have : e ∉ M := fun heM => hne (at_unique hM heM (hPM he₀) (hA w hw e he) hw₀)
        simp [this]
      · intro hn; exact absurd hA₀ hn
    rw [table, map_mul, map_sub, map_one]
    rw [table] at h1
    rw [h1, sub_self, mul_zero]
  · rw [table, map_mul, ← table, h M hM hPM, zero_mul]

/-- The covering half in operator form: `S.ev (z · rename x (acc · (1 − hPoly))) = 0`, hence
`ZeroAt` at every level. -/
theorem cover_zeroAt {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ} (hx : EdgeMap S x)
    {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc)
    {H : Finset (Vtx m n)} {A : Vtx m n → Finset (E m n)}
    (hA : ∀ w ∈ H, ∀ e ∈ A w, At w e) (hcov : ∀ w ∈ H, ∃ e ∈ P, At w e ∧ e ∈ A w) {D : ℕ}
    (hd : (acc * (1 - Mobius.allowedProd A H)).totalDegree ≤ D) (z : Poly p σ)
    (v : Alg (ZMod p) m n) (j : ℕ) :
    Graded.ZeroAt S v j (z * rename x (acc * (1 - Mobius.allowedProd A H))) := by
  have h0 := hx.identity hd fun T hT _ => cover_exact h hA hcov T hT
  rw [Graded.ZeroAt, map_mul (S.ev), h0, mul_zero]
  simp

/-- **Failure half, third bullet (exact).** A term whose diffuse set meets the discovered
matching is killed exactly by the leaf value: `acc · termPoly J` vanishes on every matching. -/
theorem fail_C_exact {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc)
    {J : Term m n} {c : E m n} (hc : c ∈ J.C) (hcP : c ∈ P) :
    ∀ M, IsMatching M → table (acc * termPoly J) M = 0 := by
  intro M hM
  by_cases hPM : P ⊆ M
  · rw [table, map_mul, termPoly, map_mul, map_prod]
    rw [prod_eq_zero hc (by rw [map_sub, map_one, eval_X, point]; simp [hPM hcP])]
    simp
  · rw [table, map_mul, ← table, h M hM hPM, zero_mul]

/-- **Failure half, first bullet (exact under `X_E`).** If a vertex `w` of `H` is covered by
an edge of `E` but no edge of `E` at `w` is allowed, then `X_E · acc · termPoly J` vanishes on
every matching (the matching edge at `w` is the `E` edge, which is not allowed). -/
theorem fail_H_exact {Eset : Finset (E m n)} {acc : Poly p (E m n)} {J : Term m n}
    (hA : ∀ w ∈ J.H, ∀ e ∈ J.A w, At w e) {w : Vtx m n} (hw : w ∈ J.H) {f : E m n}
    (hf : f ∈ Eset) (hwf : At w f) (hno : ¬ ∃ e ∈ Eset, At w e ∧ e ∈ J.A w) :
    ∀ M, IsMatching M → table (mon Eset * acc * termPoly J) M = 0 := by
  intro M hM
  rw [table, map_mul, map_mul, eval_mon]
  by_cases hEM : Eset ⊆ M
  · rw [show (if Eset ⊆ M then (1 : ZMod p) else 0) = 1 by simp [hEM], termPoly, map_mul,
      allowedProd, map_prod]
    rw [prod_eq_zero hw]
    · simp
    rw [substar, map_sum]
    refine sum_eq_zero fun e he => ?_
    rw [eval_X, point]
    have : e ∉ M := by
      intro heM
      have := at_unique hM heM (hEM hf) (hA w hw e he) hwf
      subst this
      exact hno ⟨e, hf, hwf, he⟩
    simp [this]
  · simp [hEM]

/-! ## H6 against the fixed-`U` output -/

/-- The fixed-`U` enable scalar `en_U(J)`: `U` covers every vertex of `H(J)` by an allowed edge
(MixedSwitching §Auxiliary functions; the restriction is already removed). -/
def enU (U : Finset (E m n)) (J : Term m n) : ZMod p :=
  if ∀ w ∈ J.H, ∃ e ∈ U, At w e ∧ e ∈ J.A w then 1 else 0

/-- The diffuse unhit factor `∏_{c ∈ C}(1 − X_c)`. -/
def unhit (C : Finset (E m n)) : Poly p (E m n) := ∏ c ∈ C, (1 - X c)

/-- **Success leaves**: a decided term is enabled, `en_U(J) = 1`; so the success target
`X_E·acc·(1 − en_U(J)·∏(1 − X_c))` is `X_E·acc·diffY C`, the constants seat's `c_half`. -/
theorem enU_of_decided {Eset U : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : Decided Eset U st J) : enU (p := p) U J = 1 := by
  have hc : ∀ w ∈ J.H, ∃ e ∈ U, At w e ∧ e ∈ J.A w := by
    intro w hw
    obtain ⟨e, he, hwe, hA⟩ := h.2 w hw
    exact ⟨e, (mem_inter.1 he).2, hwe, hA⟩
  unfold enU
  split_ifs
  rfl

/-- **Failure leaves, exact.** If `J` is not eligible at a leaf whose value is above `P`
(`U ⊆ E`), then `X_E · acc · en_U(J) · ∏(1 − X_c)` vanishes on
every matching: bullet 1 and bullet 2 through `en_U(J) = 0` or a collision at `w`, bullet 3
through `fail_C_exact`. -/
theorem fail_exact {Eset U : Finset (E m n)} (hU : U ⊆ Eset) {st : State m n}
    {acc : Poly p (E m n)} (h : Above st.P acc) {J : Term m n}
    (hne : ¬ Eligible Eset U st J) :
    ∀ M, IsMatching M → table (mon Eset * acc * (C (enU U J) * unhit J.C)) M = 0 := by
  intro M hM
  by_cases hen : ∀ w ∈ J.H, ∃ e ∈ U, At w e ∧ e ∈ J.A w
  · have h1 : ∀ w ∈ J.H, ∃ e ∈ Eset, At w e ∧ e ∈ J.A w := fun w hw => by
      obtain ⟨e, he, h'⟩ := hen w hw; exact ⟨e, hU he, h'⟩
    by_cases h2 : ∀ e ∈ covering Eset J, ¬ bitZero Eset U st e
    · -- bullet 3: `C` meets `P`
      have h3 : ¬ Disjoint J.C st.P := fun hd => hne ⟨h1, h2, hd⟩
      obtain ⟨c, hcC, hcP⟩ := Finset.not_disjoint_iff.1 h3
      rw [table, map_mul, map_mul, map_mul]
      by_cases hPM : st.P ⊆ M
      · have hz : eval (point M) (unhit (p := p) J.C) = 0 := by
          rw [unhit, map_prod]
          exact prod_eq_zero hcC (by rw [map_sub, map_one, eval_X, point]; simp [hPM hcP])
        rw [hz]; ring
      · have := h M hM hPM; rw [table] at this; rw [this]; ring
    · -- bullet 2: a covering `E` edge with bit `0` collides with the `U` edge at its vertex
      push Not at h2
      obtain ⟨e, hcov, hP, hE, hnU⟩ := h2
      obtain ⟨w, hw, hwe, hAe⟩ := (mem_filter.1 hcov).2
      obtain ⟨e', he'U, hwe', hAe'⟩ := hen w hw
      rw [table, map_mul, map_mul, eval_mon]
      by_cases hEM : Eset ⊆ M
      · by_cases hPM : st.P ⊆ M
        · have := at_unique hM (hPM hP) (hEM (hU he'U)) hwe hwe'
          subst this; exact absurd he'U hnU
        · have := h M hM hPM; rw [table] at this; rw [this]; ring
      · simp [hEM]
  · -- bullet 1 (and every other case with `en_U = 0`)
    have h0 : enU (p := p) U J = 0 := by
      unfold enU; split_ifs; rfl
    rw [h0, map_zero, zero_mul, mul_zero]
    simp [table]

end Cover

end TheoremP.Mobius.Leaves
