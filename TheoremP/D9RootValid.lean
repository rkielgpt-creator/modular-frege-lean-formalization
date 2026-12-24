module

public import TheoremP.D9Leaves
public import TheoremP.D9Seed

@[expose] public section

/-!
# H1: the side conditions of the stage tree hold exactly (port item 3)

`Valid (mcut k) S x X_E 1 (Stage.root …)`: every `force` node forces an edge of `E`
(`trunc_force_valid`), and every `absent` or `dead` node is at an edge conflicting with
`P ∪ E`, which kills the value exactly — through `P` by the support invariant `Above P`
(`dead_of_conflict`, preserved through cuts by `above_mcut`), through `E` by `X_E X_e = 0`
(`STree.absent_valid`).  With `Valid.toAt` this discharges H1 of `trunc_identity_at`.
The induction follows the second Lean seat's `tree_inv` (D9Leaves) block by block.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- An edge conflicting with `P ∪ E` kills `X_E · X_e · acc` exactly, for `acc` above `P`. -/
lemma conflict_valid (hx : EdgeMap S x) {Eset P : Finset (E m n)} {acc : Poly p (E m n)}
    (h : Above P acc) {e : E m n} (hc : Conflicts e (P ∪ Eset)) :
    S.ev (rename x (mon Eset) * rename x (X e * acc)) = 0 := by
  obtain ⟨f, hf, hne, w, hwe, hwf⟩ := hc
  rcases mem_union.mp hf with hP | hE
  · rw [map_mul S.ev, dead_of_conflict hx h ⟨f, hP, hne, w, hwe, hwf⟩, mul_zero]
  · exact STree.absent_valid hx hE hwe hwf (Ne.symm hne) acc

variable (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)

/-- Continuations whose trees are valid from any value above the state's `P`. -/
def VGood (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), Above st.P acc →
    Valid (mcut k) S x (rename x (mon Eset)) acc (K st)

include hx in
lemma commit_valid {K : State m n → TTree m n (Label m n)}
    (hK : VGood (S := S) (x := x) Eset k K) :
    ∀ (es : List (E m n)), (∀ e ∈ es, e ∈ Eset) → ∀ st (acc : Poly p (E m n)), Above st.P acc →
      Valid (mcut k) S x (rename x (mon Eset)) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro _ st acc h; exact hK st acc h
  | cons e es ih =>
    intro hes st acc h
    have hes' : ∀ e ∈ es, e ∈ Eset := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih hes' st acc h
    · simp only [commit, he, ite_false]
      refine ⟨trunc_force_valid hx (hes e (List.mem_cons_self ..)) acc, ih hes' _ _ ?_⟩
      exact above_mul_X h e

include hx in
lemma starBlock_valid {K : State m n → TTree m n (Label m n)}
    (hK : VGood (S := S) (x := x) Eset k K) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)), Above st.P acc →
      Valid (mcut k) S x (rename x (mon Eset)) acc (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st acc h; exact hK st acc h
  | cons w ws ih =>
    intro st acc h
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      intro e he
      have hwe : At w e := (mem_filter.mp he).2
      dsimp only
      by_cases hc : Conflicts e (st.P ∪ Eset)
      · have : ¬ (At w e ∧ ¬ Conflicts e (st.P ∪ Eset)) := fun h' => h'.2 hc
        rw [ite_cond_eq_false _ _ (eq_false this)]
        exact conflict_valid hx h hc
      · rw [ite_cond_eq_true _ _ (eq_true ⟨hwe, hc⟩)]
        split_ifs
        all_goals first
          | exact True.intro
          | (refine ih _ _ ?_; exact above_mul_X h e)
    · simp only [starBlock, hf, ite_false]; exact ih st acc h

include hx in
lemma testBlock_valid {K : State m n → TTree m n (Label m n)}
    (hK : VGood (S := S) (x := x) Eset k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), Above st.P acc →
      Valid (mcut k) S x (rename x (mon Eset)) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), Above st'.P acc' →
        Valid (mcut k) S x (rename x (mon Eset)) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h'
      show Valid (mcut k) S x (rename x (mon Eset)) (mcut k acc') _
      split_ifs with hk
      · trivial
      · exact ih _ _ (above_mcut h' k)
    intro st acc h
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st acc h
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact ⟨trunc_force_valid hx h2 acc,
        hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc)
          (above_mul_X h e)⟩
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact ⟨conflict_valid hx h h3,
        hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
          (above_mul_sub h e)⟩
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (above_mul_sub h e), hnext { st with P := insert e st.P, log := .present e :: st.log }
        (X e * acc) (above_mul_X h e)⟩

lemma endBlock_valid {K : State m n → TTree m n (Label m n)}
    (hK : VGood (S := S) (x := x) Eset k K) : VGood (S := S) (x := x) Eset k (endBlock k K) := by
  intro st acc h
  unfold endBlock
  dsimp only
  show Valid (mcut k) S x (rename x (mon Eset)) (mcut k acc) _
  split_ifs with hk
  · trivial
  · exact hK _ _ (above_mcut h k)

include hx in
lemma tree_valid (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, VGood (S := S) (x := x) Eset k (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero => intro st acc h; simp only [tree]; trivial
  | succ fuel ih =>
    intro st acc h
    simp only [tree]
    refine starBlock_valid hx Eset k (endBlock_valid Eset k ?_) true _ st acc h
    intro st1 acc1 h1
    beta_reduce
    split
    · trivial
    · next i J _ =>
      refine commit_valid hx Eset k (endBlock_valid Eset k ?_) _
        (fun e he => (mem_filter.mp (mem_toList.mp he)).1) _ _ h1
      intro st2 acc2 h2
      refine starBlock_valid hx Eset k (endBlock_valid Eset k ?_) false _ st2 acc2 h2
      intro st3 acc3 h3
      refine testBlock_valid hx Eset k (endBlock_valid Eset k ?_) _ st3 acc3 h3
      intro st4 acc4 h4
      beta_reduce
      split_ifs
      · trivial
      · exact ih _ _ h4

include hx in
/-- **H1**: the stage tree's side conditions hold exactly under the outside factor `X_E`. -/
theorem root_valid (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Valid (mcut k) S x (rename x (mon Eset)) (1 : Poly p (E m n))
      (root Eset U k family query sat) :=
  tree_valid hx Eset U k family query sat (k+1) _ 1 above_one

include hx in
/-- **H1 at a level**: the form `trunc_identity_at` takes, for any multiplier `z` and level `j`. -/
theorem root_validAt {V' : Alg (ZMod p) m n} {z : Poly p σ} {j : ℕ} (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ValidAt (mcut k) S x V' (rename x (mon Eset) * z) j (1 : Poly p (E m n))
      (root Eset U k family query sat) :=
  Valid.toAt (mcut k) (root Eset U k family query sat) (root_valid hx Eset U k family query sat)

end TheoremP.Mobius.Stage
