module

public import TheoremP.D9StageInv

@[expose] public section

/-!
# The replay: the path's state is a function of its log (D5, first part)

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: F once built.

Prior art checked (22 Dec, 22:29 UTC): no file on main rebuilds a state from its log;
`Stage.Ext` (`D9StageInv`) relates states but does not read them off the log.

The decoder recovers the steps of the path one at a time. It rebuilds the encoder's state from
the steps decoded so far: `P` is the set of edges of the `commit`, `star`, `sat`, `present` and
`force` steps, and `B` is the set of edges of the `absent` steps (`logP`, `logB`).

* `Rep st`: `st.P = logP st.log ∧ st.B = logB st.log`.
* Every state update in `commit`, `starBlock`, `testBlock`, `endBlock` and `tree` preserves
  `Rep`. `root_rep`: every leaf of `Stage.root` satisfies `Rep`.
* `logP_append`: `logP` of a log is computed step by step, so the state at any earlier point of
  the path is `logP` of the suffix of the log from that point. Since the log is most recent
  first, that suffix is the part of the log written before that point. The decoder rebuilds the
  stage's `st.P` (the `D` of `pass_of_decided_P`) from the decoded steps up to that stage.
-/

namespace TheoremP.Mobius.Stage
open Finset Matching

variable {m n : ℕ}

/-- The edges placed in `P` by a log. -/
def logP : List (Step m n) → Finset (E m n)
  | [] => ∅
  | .commit e :: l => insert e (logP l)
  | .star _ e :: l => insert e (logP l)
  | .sat _ e :: l => insert e (logP l)
  | .present e :: l => insert e (logP l)
  | .force e :: l => insert e (logP l)
  | .absent _ :: l => logP l
  | .cut _ _ :: l => logP l
  | .stage _ :: l => logP l

/-- The edges placed in `B` by a log. -/
def logB : List (Step m n) → Finset (E m n)
  | [] => ∅
  | .absent e :: l => insert e (logB l)
  | _ :: l => logB l

lemma logP_append (l l' : List (Step m n)) : logP (l ++ l') = logP l ∪ logP l' := by
  induction l with
  | nil => simp [logP]
  | cons s l ih => cases s <;> simp [logP, ih, insert_union]

lemma logB_append (l l' : List (Step m n)) : logB (l ++ l') = logB l ∪ logB l' := by
  induction l with
  | nil => simp [logB]
  | cons s l ih => cases s <;> simp [logB, ih, insert_union]

/-- The state is its log's replay. -/
def Rep (st : State m n) : Prop := st.P = logP st.log ∧ st.B = logB st.log

lemma rep_P {st : State m n} (h : Rep st) (e : E m n) (s : Step m n)
    (hs : logP (s :: st.log) = insert e (logP st.log)) (hb : logB (s :: st.log) = logB st.log) :
    Rep { st with P := insert e st.P, log := s :: st.log } :=
  ⟨by simp only [hs, h.1], by simp only [hb, h.2]⟩

lemma rep_B {st : State m n} (h : Rep st) (e : E m n) :
    Rep { st with B := insert e st.B, log := .absent e :: st.log } :=
  ⟨by simp [logP, h.1], by simp [logB, h.2]⟩

lemma rep_log {st : State m n} (h : Rep st) (s : Step m n)
    (hs : logP (s :: st.log) = logP st.log) (hb : logB (s :: st.log) = logB st.log) :
    Rep { st with log := s :: st.log } :=
  ⟨by simp only [hs, h.1], by simp only [hb, h.2]⟩

section Blocks
variable (Eset U : Finset (E m n)) (k : ℕ)

/-- Continuations whose leaves replay, from replaying states. -/
def KRep (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st, Rep st → Leaves (fun x => Rep x.2) (K st)

lemma commit_rep {K : State m n → TTree m n (Label m n)} (hK : KRep K) :
    ∀ (es : List (E m n)) st, Rep st → Leaves (fun x => Rep x.2) (commit es st K) := by
  intro es
  induction es with
  | nil => intro st h; exact hK st h
  | cons e es ih =>
    intro st h
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st h
    · simp only [commit, he, ite_false]
      exact ih _ (rep_P h e _ (by simp [logP]) (by simp [logB]))

lemma starBlock_rep {K : State m n → TTree m n (Label m n)} (hK : KRep K) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st, Rep st → Leaves (fun x => Rep x.2) (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st h; exact hK st h
  | cons w ws ih =>
    intro st h
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      intro e
      have h' := rep_P h e (if isSat then Step.sat w e else Step.star w e)
        (by cases isSat <;> simp [logP]) (by cases isSat <;> simp [logB])
      dsimp only
      by_cases hA : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · rw [if_pos hA]
        by_cases hB : e ∈ st.B
        · rw [if_pos hB]; exact h'
        · rw [if_neg hB]; exact ih _ h'
      · rw [if_neg hA]; trivial
    · simp only [starBlock, hf, ite_false]; exact ih st h

lemma testBlock_rep {K : State m n → TTree m n (Label m n)} (hK : KRep K) :
    ∀ (es : List (E m n)) st, Rep st → Leaves (fun x => Rep x.2) (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st h; exact hK st h
  | cons e es ih =>
    have hnext : ∀ st' : State m n, Rep st' →
        Leaves (fun x => Rep x.2) (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
          { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' h'
      have h'' := rep_log h' (.cut st'.P st'.B) (by simp [logP]) (by simp [logB])
      show Leaves _ (if _ then _ else _)
      split_ifs
      · exact h''
      · exact ih _ h''
    intro st h
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st h
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext _ (rep_P h e (.force e) (by simp [logP]) (by simp [logB]))
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext _ (rep_B h e)
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext _ (rep_B h e), hnext _ (rep_P h e (.present e) (by simp [logP]) (by simp [logB]))⟩

lemma endBlock_rep {K : State m n → TTree m n (Label m n)} (hK : KRep K) : KRep (endBlock k K) := by
  intro st h
  have h' := rep_log h (.cut st.P st.B) (by simp [logP]) (by simp [logB])
  show Leaves _ (if _ then _ else _)
  split_ifs
  · exact h'
  · exact hK _ h'

lemma tree_rep (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KRep (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero => intro st h; exact h
  | succ fuel ih =>
    intro st h
    simp only [tree]
    refine starBlock_rep Eset (endBlock_rep k ?_) true _ st h
    intro st1 h1
    beta_reduce
    rcases hc : candidate Eset U st1 family 0 with _ | ⟨i, J⟩
    · exact h1
    · refine commit_rep (endBlock_rep k ?_) _ _ (rep_log h1 (.stage i) (by simp [logP]) (by simp [logB]))
      intro st2 h2
      refine starBlock_rep Eset (endBlock_rep k ?_) false _ st2 h2
      intro st3 h3
      refine testBlock_rep Eset k (endBlock_rep k ?_) _ st3 h3
      intro st4 h4
      beta_reduce
      split_ifs
      · exact h4
      · exact ih _ h4

end Blocks

/-- **Every leaf of the stage tree replays its log.** -/
theorem root_rep (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Leaves (fun x => Rep x.2) (root Eset U k family query sat) :=
  tree_rep Eset U k family query sat (k+1) _ ⟨rfl, rfl⟩

end TheoremP.Mobius.Stage
