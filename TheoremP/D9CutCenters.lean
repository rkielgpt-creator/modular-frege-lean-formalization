module

public import TheoremP.D9Snap
public import TheoremP.D9TreeSide

@[expose] public section

/-!
# At most `|P|` centers on a path (port item 2, part (b) of `s₀U_inv`)

Every cut state `st` of `treeSt` has at most `|st.P|` centers in its log
(`(centersAux st.log.reverse).length ≤ st.P.card`, `treeSt_centers`): a class-query answer
`star w e` is taken only at a vertex `w` free in `P`, so its answer `e` is new in `P`; every
other step adds no center and does not shrink `P`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n : ℕ}

/-- At most `|P|` centers in the log. -/
def ICut (st : State m n) : Prop := (centersAux st.log.reverse).length ≤ st.P.card

lemma centersAux_append : ∀ (l l' : List (Step m n)),
    centersAux (l ++ l') = centersAux l ++ centersAux l'
  | [], _ => rfl
  | s :: l, l' => by cases s <;> simp [centersAux, centersAux_append l l']

lemma cent_cons (s : Step m n) (log : List (Step m n)) :
    (centersAux (s :: log).reverse).length =
      (centersAux log.reverse).length + (centersAux [s]).length := by
  rw [List.reverse_cons, centersAux_append, List.length_append]

/-- A step that is not a class-query answer, with `P` not shrinking. -/
lemma IC_step {st : State m n} (h : ICut st) (s : Step m n) (hs : (centersAux [s]).length = 0)
    {P' : Finset (E m n)} (hP : st.P ⊆ P') (B' : Finset (E m n)) (g : ℕ) (pr : List (Term m n)) :
    ICut (⟨P', B', g, pr, s :: st.log⟩ : State m n) := by
  unfold ICut at h ⊢
  rw [cent_cons, hs, add_zero]
  exact h.trans (card_le_card hP)

/-- Continuations that keep the bound. -/
def KGood (K : State m n → StList m n) : Prop := ∀ st, ICut st → ∀ s ∈ K st, ICut s

lemma commitSt_IC {K : State m n → StList m n} (hK : KGood K) :
    ∀ (es : List (E m n)) (st : State m n), ICut st → ∀ s ∈ commitSt es st K, ICut s
  | [], st, h => hK st h
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs
    · exact commitSt_IC hK es st h
    · exact commitSt_IC hK es _ (IC_step h (.commit e) rfl (subset_insert _ _) _ _ _)

variable (Eset U : Finset (E m n)) (k : ℕ)

lemma IC_answer {st : State m n} (h : ICut st) {w : Vtx m n} {e : E m n} (hw : FreeV st.P w)
    (hat : At w e) (s : Step m n) (hs : (centersAux [s]).length ≤ 1) :
    ICut (⟨insert e st.P, st.B, st.stage, st.processed, s :: st.log⟩ : State m n) := by
  have he : e ∉ st.P := fun he => hw e he hat
  unfold ICut at h ⊢
  rw [cent_cons, card_insert_of_notMem he]
  omega

lemma starBlockSt_IC (isSat : Bool) {K : State m n → StList m n} (hK : KGood K) :
    ∀ (ws : List (Vtx m n)) (st : State m n), ICut st →
      ∀ s ∈ starBlockSt Eset isSat ws st K, ICut s
  | [], st, h => hK st h
  | w :: ws, st, h => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro s hs
      obtain ⟨e, -, hs⟩ := List.mem_flatMap.mp hs
      have hans : ∀ (hat : At w e), ICut (⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ : State m n) :=
        fun hat => IC_answer h hw hat _ (by cases isSat <;> simp [centersAux])
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hs
          exact hs ▸ hans h1.1
        · simp only [if_pos h1, if_neg h2] at hs
          exact starBlockSt_IC isSat hK ws _ (hans h1.1) s hs
      · simp [if_neg h1] at hs
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_IC isSat hK ws st h

lemma testBlockSt_IC {K : State m n → StList m n} (hK : KGood K) :
    ∀ (es : List (E m n)) (st : State m n), ICut st → ∀ s ∈ testBlockSt Eset k es st K, ICut s
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State m n, ICut st' → ∀ s ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), ICut s := by
      intro st' h' s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h'
      · split_ifs at hs
        · simp at hs
        · exact testBlockSt_IC hK es _ (IC_step h' (.cut st'.P st'.B) rfl subset_rfl _ _ _) s hs
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_IC hK es st h
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]; exact hnext _ (IC_step h (.force e) rfl (subset_insert _ _) _ _ _)
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]; exact hnext _ (IC_step h (.absent e) rfl subset_rfl _ _ _)
    rw [if_neg c3]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hnext _ (IC_step h (.absent e) rfl subset_rfl _ _ _) s hs
    · exact hnext _ (IC_step h (.present e) rfl (subset_insert _ _) _ _ _) s hs

lemma endBlockSt_IC {K : State m n → StList m n} (hK : KGood K) : KGood (endBlockSt k K) := by
  intro st h s hs
  simp only [endBlockSt] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h
  · split_ifs at hs
    · simp at hs
    · exact hK _ (IC_step h (.cut st.P st.B) rfl subset_rfl _ _ _) s hs

/-- **At most `|P|` centers at every cut state of the tree.** -/
theorem treeSt_IC (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n), ICut st →
      ∀ s ∈ treeSt Eset U k family query sat fuel st, ICut s
  | 0, st, h => by intro s hs; simp [treeSt] at hs; exact hs ▸ h
  | fuel+1, st0, h0 => by
    simp only [treeSt]
    refine starBlockSt_IC Eset true (endBlockSt_IC k ?_) _ _ h0
    intro st h s hs
    dsimp only at hs
    revert hs
    cases hc : candidate Eset U st family 0 with
    | none => intro hs; simp at hs; exact hs ▸ h
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hs
      dsimp only at hs
      refine commitSt_IC (endBlockSt_IC k ?_) _ _ (IC_step h (.stage i) rfl subset_rfl _ _ _) s hs
      intro st1 h1 s1 hs1
      refine starBlockSt_IC Eset false (endBlockSt_IC k ?_) _ _ h1 s1 hs1
      intro st2 h2 s2 hs2
      refine testBlockSt_IC Eset k (endBlockSt_IC k ?_) _ _ h2 s2 hs2
      intro st3 h3 s3 hs3
      dsimp only at hs3
      split_ifs at hs3
      · simp at hs3; exact hs3 ▸ h3
      · exact treeSt_IC family query sat fuel
          { st3 with stage := st3.stage + 1, processed := J :: st3.processed } h3 s3 hs3

/-- The root's cut states. -/
theorem cut_centers_le (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {s : State m n} (hs : s ∈ treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩) :
    (centersAux s.log.reverse).length ≤ s.P.card :=
  treeSt_IC Eset U k family query sat (k+1) _ (by simp [ICut, centersAux]) s hs

end TheoremP.Mobius.Stage
