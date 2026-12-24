module

public import TheoremP.D9TreeSide
public import TheoremP.D9StageInv

@[expose] public section

/-!
# The centers of a path are distinct and covered: the tree already skips covered centers

The lead's question on `slotsAux` (every class-query answer `star w e` gets a slot): the hand
proof orients the simultaneous answers by "sequentially covering the selected vertices in a
fixed order and skipping any already covered by another answer" (MixedSwitching l. 89).  In
`Stage.starBlock` this skip is part of the tree: a star at `w` is asked only when
`FreeV st.P w`, and its answer enters `P` at once.  So a logged `star w e` never has a center
that an earlier answer covers, and no skip is needed in `slotsAux`.

* `CInv st`: the centers of `st.log` are pairwise distinct, and each is covered by `st.P`.
* `tree_centers`, `root_centers`: `CInv` holds at every leaf of the stage tree.

Consequently the slots of `s₀` are in bijection with the simultaneous answers of the path,
their centers are distinct (the row/column half of the freshness that `nodup_layer` needs;
the partner half is `cstate_fresh` with the centers in the starting `used`).

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n : ℕ}

/-- Centers distinct, and each covered by the discovered matching. -/
def CInv (st : State m n) : Prop :=
  (centersAux st.log).Nodup ∧ ∀ w ∈ centersAux st.log, ¬ FreeV st.P w

lemma not_freeV_mono {P P' : Finset (E m n)} (h : P ⊆ P') {w : Vtx m n} (hw : ¬ FreeV P w) :
    ¬ FreeV P' w := fun hf => hw fun e he => hf e (h he)

/-- A step that keeps the centers and does not shrink `P`. -/
lemma CInv.step {st st' : State m n} (hP : st.P ⊆ st'.P)
    (hl : centersAux st'.log = centersAux st.log) (h : CInv st) : CInv st' :=
  ⟨hl ▸ h.1, fun w hw => not_freeV_mono hP (h.2 w (hl ▸ hw))⟩

/-- A class-query answer at a free center. -/
lemma CInv.star {st st' : State m n} {w : Vtx m n} {e : E m n} (hw : FreeV st.P w)
    (hwe : At w e) (hP : st'.P = insert e st.P)
    (hl : centersAux st'.log = w :: centersAux st.log) (h : CInv st) : CInv st' := by
  refine ⟨hl ▸ List.nodup_cons.mpr ⟨fun hmem => h.2 w hmem hw, h.1⟩, fun w' hw' => ?_⟩
  rw [hl] at hw'
  rcases List.mem_cons.mp hw' with rfl | hw'
  · exact fun hf => hf e (hP ▸ mem_insert_self e _) hwe
  · exact not_freeV_mono (hP ▸ subset_insert _ _) (h.2 w' hw')

variable (Eset U : Finset (E m n)) (k : ℕ)

abbrev CQ : Label m n → Prop := fun x => CInv x.2

theorem commit_centers {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, CInv st → Leaves CQ (K st)) :
    ∀ (es : List (E m n)) (st : State m n), CInv st → Leaves CQ (commit es st K)
  | [], st, h => hK st h
  | e :: es, st, h => by
    unfold commit
    by_cases he : e ∈ st.P
    · simp only [he, ↓reduceIte]
      exact commit_centers hK es st h
    · simp only [he, ↓reduceIte]
      exact commit_centers hK es _ (h.step (subset_insert _ _) rfl)

theorem starBlock_centers (isSat : Bool) {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, CInv st → Leaves CQ (K st)) :
    ∀ (ws : List (Vtx m n)) (st : State m n), CInv st →
      Leaves CQ (starBlock Eset isSat ws st K)
  | [], st, h => hK st h
  | w :: ws, st, h => by
    unfold starBlock
    by_cases hf : FreeV st.P w
    · simp only [hf, ↓reduceIte]
      intro e
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · have h' : CInv { st with P := insert e st.P, log :=
            (if isSat then Step.sat w e else Step.star w e) :: st.log } := by
          cases isSat
          · exact h.star hf h1.1 rfl rfl
          · exact h.step (subset_insert _ _) rfl
        simp only [h1]
        by_cases h2 : e ∈ st.B
        · simp only [h2, ↓reduceIte]
          exact h'
        · simp only [h2, ↓reduceIte]
          exact starBlock_centers isSat hK ws _ h'
      · simp only [h1, ↓reduceIte]
        trivial
    · simp only [hf, ↓reduceIte]
      exact starBlock_centers isSat hK ws st h

theorem testBlock_centers {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, CInv st → Leaves CQ (K st)) :
    ∀ (es : List (E m n)) (st : State m n), CInv st → Leaves CQ (testBlock Eset k es st K)
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State m n, CInv st' → Leaves CQ (.cut (if k ≤ st'.P.card then
        .leaf (.cutoff, { st' with log := .cut st'.P st'.B :: st'.log })
        else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' h'
      have hc : CInv { st' with log := .cut st'.P st'.B :: st'.log } :=
        h'.step Subset.rfl rfl
      by_cases hk : k ≤ st'.P.card
      · simp only [hk, ↓reduceIte]; exact hc
      · simp only [hk, ↓reduceIte]; exact testBlock_centers hK es _ hc
    unfold testBlock
    dsimp only
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [h1, ↓reduceIte]
      exact testBlock_centers hK es st h
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e ∈ Eset
      · simp only [h2, ↓reduceIte]
        exact hnext { st with P := insert e st.P, log := .force e :: st.log }
          (h.step (subset_insert _ _) rfl)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : Conflicts e (st.P ∪ Eset)
        · simp only [h3, ↓reduceIte]
          exact hnext { st with B := insert e st.B, log := .absent e :: st.log }
            (h.step Subset.rfl rfl)
        · simp only [h3, ↓reduceIte]
          exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log }
              (h.step Subset.rfl rfl),
            hnext { st with P := insert e st.P, log := .present e :: st.log }
              (h.step (subset_insert _ _) rfl)⟩

theorem endBlock_centers {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, CInv st → Leaves CQ (K st)) (st : State m n) (h : CInv st) :
    Leaves CQ (endBlock k K st) := by
  unfold endBlock
  have hc : CInv { st with log := .cut st.P st.B :: st.log } := h.step Subset.rfl rfl
  by_cases hk : k ≤ st.P.card
  · simp only [hk, ↓reduceIte]; exact hc
  · simp only [hk, ↓reduceIte]; exact hK _ hc

/-- **Every leaf of the stage tree**: the centers of its path are pairwise distinct and each
is covered by the leaf's `P`. -/
theorem tree_centers (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n), CInv st0 →
      Leaves CQ (tree Eset U k family query sat fuel st0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st0 h
    unfold tree
    exact h
  | succ fuel ih =>
    intro st0 h0
    unfold tree
    refine starBlock_centers Eset true
      (fun sA hA => endBlock_centers k (fun st hst => ?_) sA hA) _ st0 h0
    cases hcand : candidate Eset U st family 0 with
    | none => exact hst
    | some r =>
      obtain ⟨i, J⟩ := r
      dsimp only
      refine commit_centers (fun sC hC => endBlock_centers k (fun st1 h1 => ?_) sC hC) _ _
        (hst.step (st' := { st with log := .stage i :: st.log }) Subset.rfl rfl)
      refine starBlock_centers Eset false
        (fun sS hS => endBlock_centers k (fun st2 h2 => ?_) sS hS) _ st1 h1
      refine testBlock_centers Eset k
        (fun sT hT => endBlock_centers k (fun st3 h3 => ?_) sT hT) _ st2 h2
      by_cases hdec : Decided Eset U st3 J
      · simp only [hdec, ↓reduceIte]
        exact h3
      · simp only [hdec, ↓reduceIte]
        exact ih _ (h3.step
          (st' := { st3 with stage := st3.stage + 1, processed := J :: st3.processed })
          Subset.rfl rfl)

theorem root_centers (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Leaves CQ (root Eset U k family query sat) :=
  tree_centers Eset U k family query sat (k+1) _ ⟨List.nodup_nil, fun w hw => by
    simp [centersAux] at hw⟩

lemma centersAux_append (l l' : List (Step m n)) :
    centersAux (l ++ l') = centersAux l ++ centersAux l' := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [centersAux, ih]

lemma centersAux_reverse (l : List (Step m n)) :
    centersAux l.reverse = (centersAux l).reverse := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.reverse_cons, centersAux_append, ih]
    cases s <;> simp [centersAux]

/-- In the order used by `s₀` (chronological): the centers of every leaf's path are distinct. -/
theorem root_centers_nodup (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Leaves (fun x => (centersAux x.2.log.reverse).Nodup) (root Eset U k family query sat) :=
  Leaves.mono (fun x h => by rw [centersAux_reverse]; exact List.nodup_reverse.mpr h.1) _
    (root_centers Eset U k family query sat)

end TheoremP.Mobius.Stage
