module

public import TheoremP.D9Stage

@[expose] public section

/-!
# The cut snapshots with their whole `State` (port item 2, witness logs)

`treeS` (companion reader, `D9Stage`) records each cut node of `root` as its pair `(P, B)`.
The decoder needs the whole state of a cut, its log in particular (the witness path of a
support, `D9UnionState`).  `commitSt`, `starBlockSt`, `testBlockSt`, `endBlockSt`, `treeSt`
mirror `commitS` … `treeS` node for node and return the `State` of every cut node, and
`treeSt_map` proves that projecting each state to `(P, B)` gives back `treeS` exactly.
So `globalFamily` is the union of `allSupports k st.P st.B` over the states of `treeSt`
(`globalFamily_eq`), and every member has a cut state, with its log, that produces it
(`exists_state_of_mem_globalFamily`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n : ℕ}

/-- The states of the cut nodes. -/
abbrev StList (m n : ℕ) := List (State m n)

/-- The pair of a state. -/
def pb (st : State m n) : Finset (E m n) × Finset (E m n) := (st.P, st.B)

def commitSt : List (E m n) → State m n → (State m n → StList m n) → StList m n
  | [], st, K => K st
  | e :: es, st, K =>
    if e ∈ st.P then commitSt es st K
    else commitSt es { st with P := insert e st.P, log := .commit e :: st.log } K

variable (Eset U : Finset (E m n)) (k : ℕ)

def starBlockSt (isSat : Bool) : List (Vtx m n) → State m n → (State m n → StList m n) →
    StList m n
  | [], st, K => K st
  | w :: ws, st, K =>
    if FreeV st.P w then
      (edgesAt w).toList.flatMap fun e =>
        let s : Step m n := if isSat then Step.sat w e else Step.star w e
        let st' : State m n := { st with P := insert e st.P, log := s :: st.log }
        if At w e ∧ ¬ Conflicts e (st.P ∪ Eset) then
          if e ∈ st.B then [st']
          else starBlockSt isSat ws st' K
        else []
    else starBlockSt isSat ws st K

def testBlockSt : List (E m n) → State m n → (State m n → StList m n) → StList m n
  | [], st, K => K st
  | e :: es, st, K =>
    let next : State m n → StList m n := fun st' =>
      let st'' : State m n := { st' with log := .cut st'.P st'.B :: st'.log }
      st' :: (if k ≤ st'.P.card then [] else testBlockSt es st'' K)
    if e ∈ st.P ∨ e ∈ st.B then testBlockSt es st K
    else if e ∈ Eset then next { st with P := insert e st.P, log := .force e :: st.log }
    else if Conflicts e (st.P ∪ Eset) then
      next { st with B := insert e st.B, log := .absent e :: st.log }
    else next { st with B := insert e st.B, log := .absent e :: st.log } ++
         next { st with P := insert e st.P, log := .present e :: st.log }

def endBlockSt (K : State m n → StList m n) (st : State m n) : StList m n :=
  let st' : State m n := { st with log := .cut st.P st.B :: st.log }
  st :: (if k ≤ st.P.card then [] else K st')

def treeSt (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ℕ → State m n → StList m n
  | 0, st => [st]
  | fuel+1, st0 =>
    starBlockSt Eset true (sat st0) st0 <| endBlockSt k fun st =>
    match candidate Eset U st family 0 with
    | none => [st]
    | some (i, J) =>
      commitSt ((covering Eset J).toList) { st with log := .stage i :: st.log } <|
        endBlockSt k fun st1 =>
      starBlockSt Eset false (query st1 J) st1 <| endBlockSt k fun st2 =>
      testBlockSt Eset k (J.C.toList) st2 <| endBlockSt k fun st3 =>
      if Decided Eset U st3 J then [st3]
      else treeSt family query sat fuel
        { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

/-! ### The projection to `(P, B)` is `treeS` -/

lemma commitSt_map (K : State m n → StList m n) (K' : State m n → CutList m n)
    (hK : ∀ st, (K st).map pb = K' st) :
    ∀ (es : List (E m n)) (st : State m n), (commitSt es st K).map pb = commitS es st K'
  | [], st => by simp [commitSt, commitS, hK]
  | e :: es, st => by
    simp only [commitSt, commitS]
    split_ifs <;> exact commitSt_map K K' hK es _

lemma starBlockSt_map (isSat : Bool) (K : State m n → StList m n) (K' : State m n → CutList m n)
    (hK : ∀ st, (K st).map pb = K' st) :
    ∀ (ws : List (Vtx m n)) (st : State m n),
      (starBlockSt Eset isSat ws st K).map pb = starBlockS Eset isSat ws st K'
  | [], st => by simp [starBlockSt, starBlockS, hK]
  | w :: ws, st => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, starBlockS, if_pos hw, List.map_flatMap]
      refine congrArg (fun f => List.flatMap f _) (funext fun e => ?_)
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.map_cons, List.map_nil, pb]
        · simp only [if_pos h1, if_neg h2]
          exact starBlockSt_map isSat K K' hK ws _
      · simp only [if_neg h1, List.map_nil]
    · simp only [starBlockSt, starBlockS, if_neg hw]
      exact starBlockSt_map isSat K K' hK ws st

lemma testBlockSt_map (K : State m n → StList m n) (K' : State m n → CutList m n)
    (hK : ∀ st, (K st).map pb = K' st) :
    ∀ (es : List (E m n)) (st : State m n),
      (testBlockSt Eset k es st K).map pb = testBlockS Eset k es st K'
  | [], st => by simp [testBlockSt, testBlockS, hK]
  | e :: es, st => by
    simp only [testBlockSt, testBlockS]
    split_ifs <;> simp [pb, List.map_append, testBlockSt_map K K' hK es]

lemma endBlockSt_map (K : State m n → StList m n) (K' : State m n → CutList m n)
    (hK : ∀ st, (K st).map pb = K' st) (st : State m n) :
    (endBlockSt k K st).map pb = endBlockS k K' st := by
  simp only [endBlockSt, endBlockS]
  split_ifs <;> simp [pb, hK]

/-- **The projection of the state snapshots is `treeS`.** -/
theorem treeSt_map (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n),
      (treeSt Eset U k family query sat fuel st).map pb = treeS Eset U k family query sat fuel st
  | 0, st => by simp [treeSt, treeS, pb]
  | fuel+1, st0 => by
    simp only [treeSt, treeS]
    refine starBlockSt_map Eset true _ _ (fun st => endBlockSt_map k _ _ (fun st => ?_) st) _ _
    cases hc : candidate Eset U st family 0 with
    | none => simp [pb]
    | some q =>
      obtain ⟨i, J⟩ := q
      refine commitSt_map _ _ (fun st1 => endBlockSt_map k _ _ (fun st1 => ?_) st1) _ _
      refine starBlockSt_map Eset false _ _
        (fun st2 => endBlockSt_map k _ _ (fun st2 => ?_) st2) _ _
      refine testBlockSt_map Eset k _ _ (fun st3 => endBlockSt_map k _ _ (fun st3 => ?_) st3) _ _
      split_ifs
      · simp [pb]
      · exact treeSt_map family query sat fuel _

/-- `globalFamily` over the state snapshots. -/
theorem globalFamily_eq (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    globalFamily Eset U k family query sat =
      ((treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩).map
        fun st => allSupports k st.P st.B).foldr (· ∪ ·) ∅ := by
  rw [globalFamily, ← treeSt_map, List.map_map]
  rfl

/-- **Every member of `globalFamily` comes from a cut state** (with its log). -/
theorem exists_state_of_mem_globalFamily (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {T : Finset (E m n)} (h : T ∈ globalFamily Eset U k family query sat) :
    ∃ st ∈ treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩,
      T ∈ allSupports k st.P st.B := by
  rw [globalFamily_eq] at h
  generalize treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩ = L at h ⊢
  induction L with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, mem_union] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨st, hst, hT⟩ := ih h
      exact ⟨st, List.mem_cons_of_mem _ hst, hT⟩

end TheoremP.Mobius.Stage
