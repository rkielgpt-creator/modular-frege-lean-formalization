module

public import TheoremP.D9Leaves
public import TheoremP.D9Tails

@[expose] public section

/-!
# The stage tree's support invariants at every leaf (H2, H4 and the C half of H6)

HELD (H10). Second Lean seat, P vs NP team. Extends `D9Leaves.root_inv` with the constants
seat's invariants (`D9Tails.lean`): along `Stage.root` under the matching cut `mcut k`, every
leaf value `acc` with leaf state `(P, B)` satisfies

* `Above P acc` (companion reader's `D9Valid`),
* `Within (P ∪ B) acc`,
* `SmallOff c k acc` for every `c ∈ B` (every edge recorded absent on the path),

and cutoff leaves have value exactly `0` (`root_inv2`). These are the hypotheses of
`tails_of_family`/`tails_of_supports` (H4 at `discarded` leaves) and `c_half` (the C half of H6
at success leaves).
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage

variable {m n p : ℕ} [Fact p.Prime]

/-- The state invariant. -/
def LInv (k : ℕ) (P B : Finset (E m n)) (acc : Poly p (E m n)) : Prop :=
  Above P acc ∧ Within (P ∪ B) acc ∧ ∀ c ∈ B, SmallOff c k acc

/-- The leaf invariant. -/
def Inv2 (k : ℕ) (a : Label m n) (acc : Poly p (E m n)) : Prop :=
  LInv k a.2.P a.2.B acc ∧ (a.1 = .cutoff → acc = 0)

variable {k : ℕ} {P B : Finset (E m n)} {acc : Poly p (E m n)}

lemma sX (h : LInv k P B acc) (e : E m n) : LInv k (insert e P) B (X e * acc) :=
  ⟨above_mul_X h.1 e, within_mono (within_mul_X h.2.1 e) (by
    intro i hi
    simp only [mem_insert, mem_union] at hi ⊢
    tauto), fun c hc => smallOff_mul (h.2.2 c hc) _⟩

lemma sSub (h : LInv k P B acc) (e : E m n) : LInv k P (insert e B) ((1 - X e) * acc) :=
  ⟨above_mul_sub h.1 e, within_mono (within_mul_sub h.2.1 e) (by
    intro i hi
    simp only [mem_insert, mem_union] at hi ⊢
    tauto), fun c hc => by
      rcases mem_insert.1 hc with rfl | hc
      · exact smallOff_sub c k acc
      · exact smallOff_mul (h.2.2 c hc) _⟩

lemma sCut (h : LInv k P B acc) : LInv k P B (TTree.mcut k acc) :=
  ⟨above_mcut h.1 k, within_mcut h.2.1 k, fun c hc => smallOff_mcut (h.2.2 c hc)⟩

section Inv2
variable (Eset U : Finset (E m n)) (k : ℕ)

/-- Continuations that keep the invariant. -/
def KGood2 (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), LInv k st.P st.B acc →
    AtLeaves (TTree.mcut k) (Inv2 (p := p) k) acc (K st)

lemma commit_inv2 {K : State m n → TTree m n (Label m n)} (hK : KGood2 (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      AtLeaves (TTree.mcut k) (Inv2 (p := p) k) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    intro st acc h
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st acc h
    · simp only [commit, he, ite_false]
      refine ih _ _ ?_; exact sX h e

lemma starBlock_inv2 {K : State m n → TTree m n (Label m n)} (hK : KGood2 (p := p) k K)
    (isSat : Bool) : ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      AtLeaves (TTree.mcut k) (Inv2 (p := p) k) acc (starBlock Eset isSat ws st K) := by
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
        | exact ⟨sCut (sX h e), fun h' => by cases h'⟩
        | (refine ih _ _ ?_; exact sX h e)
    · simp only [starBlock, hf, ite_false]; exact ih st acc h

lemma testBlock_inv2 {K : State m n → TTree m n (Label m n)} (hK : KGood2 (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      AtLeaves (TTree.mcut k) (Inv2 (p := p) k) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), LInv k st'.P st'.B acc' →
        AtLeaves (TTree.mcut k) (Inv2 (p := p) k) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h'
      show AtLeaves (TTree.mcut k) (Inv2 (p := p) k) (TTree.mcut k acc') _
      split_ifs with hk
      · exact ⟨sCut h', fun _ => Leaves.mcut_above_zero h'.1 hk⟩
      · refine ih _ _ ?_; exact sCut h'
    intro st acc h
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st acc h
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc)
        (sX h e)
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (sSub h e)
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (sSub h e), hnext { st with P := insert e st.P, log := .present e :: st.log }
        (X e * acc) (sX h e)⟩

lemma endBlock_inv2 {K : State m n → TTree m n (Label m n)} (hK : KGood2 (p := p) k K) :
    KGood2 (p := p) k (endBlock k K) := by
  intro st acc h
  unfold endBlock
  dsimp only
  show AtLeaves (TTree.mcut k) (Inv2 (p := p) k) (TTree.mcut k acc) _
  split_ifs with hk
  · exact ⟨sCut h, fun _ => Leaves.mcut_above_zero h.1 hk⟩
  · exact hK _ _ (sCut h)

lemma tree_inv2 (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KGood2 (p := p) k (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h
    simp only [tree]
    show AtLeaves (TTree.mcut k) (Inv2 (p := p) k) (TTree.mcut k acc) _
    refine ⟨sCut h, fun hc => ?_⟩
    by_cases hk : k ≤ st.P.card
    · exact Leaves.mcut_above_zero h.1 hk
    · simp [hk] at hc
  | succ fuel ih =>
    intro st acc h
    simp only [tree]
    refine starBlock_inv2 Eset k (endBlock_inv2 k ?_) true _ st acc h
    intro st1 acc1 h1
    beta_reduce
    split
    · exact ⟨sCut h1, fun hc => by cases hc⟩
    · refine commit_inv2 k (endBlock_inv2 k ?_) _ _ _ h1
      intro st2 acc2 h2
      refine starBlock_inv2 Eset k (endBlock_inv2 k ?_) false _ st2 acc2 h2
      intro st3 acc3 h3
      refine testBlock_inv2 Eset k (endBlock_inv2 k ?_) _ st3 acc3 h3
      intro st4 acc4 h4
      beta_reduce
      split_ifs
      · exact ⟨sCut h4, fun hc => by cases hc⟩
      · exact ih _ _ h4

/-- **The stage tree keeps the invariant**: at every leaf of `root`, under the matching cut,
the value lies above the leaf's `P`, and cutoff leaves have value exactly `0`. -/
theorem root_inv2 (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (Inv2 (p := p) k) (1 : Poly p (E m n)) (root Eset U k family query sat) :=
  tree_inv2 Eset U k family query sat (k+1) _ 1 ⟨above_one, within_one _, fun c hc => by simp at hc⟩


end Inv2

end TheoremP.Mobius.Leaves
