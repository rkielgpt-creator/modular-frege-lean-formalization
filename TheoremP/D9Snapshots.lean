module

public import TheoremP.D9Tails
public import TheoremP.D9StageInv

@[expose] public section

/-!
# `Above P` and `Within (P ∪ B)` at every cut of the stage tree (port item 2, H2/H4 input)

`D9Tails` reduces the per-cut tail equation (H2) and the discarded leaves (H4) to two facts
about the value `acc` entering a cut whose snapshot is `(P, B)`: `Above P acc` and
`Within (P ∪ B) acc`, together with `allSupports k P B` being part of the family on which
`X_T ≡ 0` is known.  This file proves all three **at every cut of `Stage.tree`**, by
induction over the tree (`tree_snap`, `root_snap`):

* the value entering the cut is `Above P` and `Within (P ∪ B)` for the state `(P, B)` at
  the cut (every edge the path multiplies in goes to `P` or to `B`, forced edges of `E`
  included, so `E` need not be added to `Z`);
* at every leaf below the cut, `allSupports k P B ⊆ pathFamily k` of that leaf's state
  (the snapshot is either logged, `Step.cut P B`, or is the leaf's own state).

The cut is `TTree.mcut k`, as in `trunc_identity_at` and `root_inv`.

**Remark for the assembly.**  The third clause is over the leaves *below* the cut.  A cut
all of whose descendants are `dead` has no leaf, so its snapshot family is then in no
`pathFamily`; a global family built only from the leaves' `pathFamily` misses it.  The
first two clauses hold there regardless.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree
set_option linter.unusedSectionVars false
variable {m n : ℕ}

/-! ## Logged snapshots are part of the path family -/

lemma cutSnapshots_append (l l' : List (Step m n)) :
    cutSnapshots (l ++ l') = cutSnapshots l ++ cutSnapshots l' := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [cutSnapshots, ih]

lemma sub_foldr_union {A : Finset (Finset (E m n))} :
    ∀ L : List (Finset (Finset (E m n))), A ∈ L → A ⊆ L.foldr (· ∪ ·) ∅
  | [], h => by simp at h
  | B :: L, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact subset_union_left
    · exact (sub_foldr_union L h).trans subset_union_right

/-- A snapshot logged before the leaf is part of the leaf's path family. -/
lemma snapshot_sub_pathFamily (k : ℕ) {P B : Finset (E m n)} {lg : List (Step m n)}
    (h : (P, B) ∈ cutSnapshots lg) {st : State m n} (hl : ∃ l, st.log = l ++ lg) :
    allSupports k P B ⊆ pathFamily k st := by
  obtain ⟨l, hl⟩ := hl
  refine Subset.trans (sub_foldr_union _ ?_) subset_union_right
  rw [hl, cutSnapshots_append]
  exact List.mem_map.mpr ⟨(P, B), List.mem_append_right _ h, rfl⟩

/-! ## The invariant -/

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- The property at a cut: the incoming value is `Above P` and `Within (P ∪ B)` for a
snapshot `(P, B)` whose supports are in the path family of every leaf below the cut. -/
def CutOK (acc : Poly p (E m n)) (t : TTree m n (Label m n)) : Prop :=
  ∃ P B, Above P acc ∧ Within (P ∪ B) acc ∧
    Leaves (fun x => allSupports k P B ⊆ pathFamily k x.2) t

/-- `CutOK` at every cut, with cut `mcut k`. -/
def Snap (acc : Poly p (E m n)) (t : TTree m n (Label m n)) : Prop :=
  AtCuts (mcut k) (CutOK p k) acc t

/-- The invariant of a subtree entered at state `st`: every value above `st.P` and within
`st.P ∪ st.B` gives `Snap`, and every leaf's log extends `st.log`. -/
def SInv (st : State m n) (t : TTree m n (Label m n)) : Prop :=
  (∀ acc : Poly p (E m n), Above st.P acc → Within (st.P ∪ st.B) acc → Snap p k acc t) ∧
    Leaves (fun x => ∃ l, x.2.log = l ++ st.log) t

variable {p k}

lemma log_up {st st' : State m n} (hl : ∃ l, st'.log = l ++ st.log)
    (t : TTree m n (Label m n)) (h : Leaves (fun x => ∃ l, x.2.log = l ++ st'.log) t) :
    Leaves (fun x => ∃ l, x.2.log = l ++ st.log) t := by
  obtain ⟨l', hl'⟩ := hl
  exact Leaves.mono (fun x ⟨l, hx⟩ => ⟨l ++ l', by rw [hx, hl', List.append_assoc]⟩) t h

/-- Same `(P, B)`, longer log. -/
lemma SInv.relabel {st st' : State m n} {t : TTree m n (Label m n)} (hP : st'.P = st.P)
    (hB : st'.B = st.B) (hl : ∃ l, st'.log = l ++ st.log) (h : SInv p k st' t) :
    SInv p k st t :=
  ⟨fun acc ha hz => h.1 acc (hP ▸ ha) (by rw [hP, hB]; exact hz), log_up hl t h.2⟩

lemma SInv.dead (st : State m n) : SInv p k st (.dead : TTree m n (Label m n)) :=
  ⟨fun _ _ _ => trivial, trivial⟩

lemma SInv.force {st st' : State m n} {t : TTree m n (Label m n)} {e : E m n}
    (hP : st'.P = insert e st.P) (hB : st'.B = st.B) (hl : ∃ l, st'.log = l ++ st.log)
    (h : SInv p k st' t) : SInv p k st (.force e t) := by
  refine ⟨fun acc ha hz => ?_, log_up hl t h.2⟩
  refine h.1 (X e * acc) (hP ▸ above_mul_X ha e) ?_
  rw [hP, hB, insert_union]
  exact within_mul_X hz e

lemma SInv.absent {st st' : State m n} {t : TTree m n (Label m n)} {e : E m n}
    (hP : st'.P = st.P) (hB : st'.B = insert e st.B) (hl : ∃ l, st'.log = l ++ st.log)
    (h : SInv p k st' t) : SInv p k st (.absent e t) := by
  refine ⟨fun acc ha hz => ?_, log_up hl t h.2⟩
  refine h.1 ((1 - X e) * acc) (hP ▸ above_mul_sub ha e) ?_
  rw [hP, hB, union_insert]
  exact within_mul_sub hz e

lemma SInv.test {st st0 st1 : State m n} {t0 t1 : TTree m n (Label m n)} {e : E m n}
    (hP0 : st0.P = st.P) (hB0 : st0.B = insert e st.B) (hl0 : ∃ l, st0.log = l ++ st.log)
    (h0 : SInv p k st0 t0)
    (hP1 : st1.P = insert e st.P) (hB1 : st1.B = st.B) (hl1 : ∃ l, st1.log = l ++ st.log)
    (h1 : SInv p k st1 t1) : SInv p k st (.test e t0 t1) :=
  ⟨fun acc ha hz => ⟨(SInv.absent (t := t0) hP0 hB0 hl0 h0).1 acc ha hz,
      (SInv.force (t := t1) hP1 hB1 hl1 h1).1 acc ha hz⟩,
    log_up hl0 t0 h0.2, log_up hl1 t1 h1.2⟩

lemma SInv.star {st : State m n} {w : Vtx m n} {c : E m n → TTree m n (Label m n)}
    (h : ∀ e, ∃ st' : State m n, st'.P = insert e st.P ∧ st'.B = st.B ∧
      (∃ l, st'.log = l ++ st.log) ∧ SInv p k st' (c e)) : SInv p k st (.star w c) := by
  refine ⟨fun acc ha hz e _ => ?_, fun e => ?_⟩
  · obtain ⟨st', hP, hB, hl, h'⟩ := h e
    exact (SInv.force (t := c e) hP hB hl h').1 acc ha hz
  · obtain ⟨st', _, _, hl, h'⟩ := h e
    exact log_up hl _ h'.2

/-- A cut directly above a leaf at the same state: the snapshot is the leaf's own state. -/
lemma SInv.cutLeaf (o : Outcome) (st : State m n) :
    SInv p k st (.cut (.leaf (o, st))) :=
  ⟨fun _ ha hz => ⟨⟨st.P, st.B, ha, hz, allSupports_sub_pathFamily k st⟩, trivial⟩,
    ⟨[], rfl⟩⟩

/-- A logged cut with its cutoff check. -/
lemma SInv.endCut (st : State m n) (t : TTree m n (Label m n))
    (h : SInv p k { st with log := .cut st.P st.B :: st.log } t) :
    SInv p k st (.cut (if k ≤ st.P.card then
      .leaf (.cutoff, { st with log := .cut st.P st.B :: st.log }) else t)) := by
  have hl : ∃ l, ({ st with log := .cut st.P st.B :: st.log } : State m n).log = l ++ st.log :=
    ⟨[_], rfl⟩
  by_cases hk : k ≤ st.P.card
  · simp only [hk, ↓reduceIte]
    exact ⟨fun _ ha hz => ⟨⟨st.P, st.B, ha, hz,
      allSupports_sub_pathFamily k { st with log := .cut st.P st.B :: st.log }⟩, trivial⟩, hl⟩
  · simp only [hk, ↓reduceIte]
    refine ⟨fun acc ha hz => ⟨⟨st.P, st.B, ha, hz, ?_⟩, ?_⟩, log_up hl t h.2⟩
    · exact Leaves.mono (fun x hx => snapshot_sub_pathFamily k
        (lg := .cut st.P st.B :: st.log) (by simp [cutSnapshots]) hx) t h.2
    · exact h.1 (mcut k acc) (above_mcut ha k) (within_mcut hz k)

/-! ## The blocks -/

variable (Eset U : Finset (E m n))

theorem commit_snap {K : State m n → TTree m n (Label m n)} (hK : ∀ st, SInv p k st (K st)) :
    ∀ (es : List (E m n)) (st : State m n), SInv p k st (commit es st K)
  | [], st => hK st
  | e :: es, st => by
    unfold commit
    by_cases he : e ∈ st.P
    · simp only [he, ↓reduceIte]
      exact commit_snap hK es st
    · simp only [he, ↓reduceIte]
      exact SInv.force (st' := { st with P := insert e st.P, log := .commit e :: st.log })
        rfl rfl ⟨[_], rfl⟩ (commit_snap hK es _)

theorem starBlock_snap (isSat : Bool) {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, SInv p k st (K st)) :
    ∀ (ws : List (Vtx m n)) (st : State m n), SInv p k st (starBlock Eset isSat ws st K)
  | [], st => hK st
  | w :: ws, st => by
    unfold starBlock
    by_cases hf : FreeV st.P w
    · simp only [hf, ↓reduceIte]
      refine SInv.star fun e => ⟨{ st with P := insert e st.P, log :=
        (if isSat then Step.sat w e else Step.star w e) :: st.log }, rfl, rfl, ⟨[_], rfl⟩, ?_⟩
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · simp only [h1]
        by_cases h2 : e ∈ st.B
        · simp only [h2, ↓reduceIte]
          exact SInv.cutLeaf _ _
        · simp only [h2, ↓reduceIte]
          exact starBlock_snap isSat hK ws _
      · simp only [h1, ↓reduceIte]
        exact SInv.dead _
    · simp only [hf, ↓reduceIte]
      exact starBlock_snap isSat hK ws st

theorem testBlock_snap {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, SInv p k st (K st)) :
    ∀ (es : List (E m n)) (st : State m n), SInv p k st (testBlock Eset k es st K)
  | [], st => hK st
  | e :: es, st => by
    have hnext : ∀ st' : State m n, SInv p k st' (.cut (if k ≤ st'.P.card then
        .leaf (.cutoff, { st' with log := .cut st'.P st'.B :: st'.log })
        else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) :=
      fun st' => SInv.endCut st' _ (testBlock_snap hK es _)
    unfold testBlock
    dsimp only
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [h1, ↓reduceIte]
      exact testBlock_snap hK es st
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e ∈ Eset
      · simp only [h2, ↓reduceIte]
        exact SInv.force (st' := { st with P := insert e st.P, log := .force e :: st.log })
          rfl rfl ⟨[_], rfl⟩ (hnext _)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : Conflicts e (st.P ∪ Eset)
        · simp only [h3, ↓reduceIte]
          exact SInv.absent (st' := { st with B := insert e st.B, log := .absent e :: st.log })
            rfl rfl ⟨[_], rfl⟩ (hnext _)
        · simp only [h3, ↓reduceIte]
          exact SInv.test (st0 := { st with B := insert e st.B, log := .absent e :: st.log })
            (st1 := { st with P := insert e st.P, log := .present e :: st.log })
            rfl rfl ⟨[_], rfl⟩ (hnext _) rfl rfl ⟨[_], rfl⟩ (hnext _)

theorem endBlock_snap {K : State m n → TTree m n (Label m n)}
    (hK : ∀ st, SInv p k st (K st)) (st : State m n) : SInv p k st (endBlock k K st) := by
  unfold endBlock
  exact SInv.endCut st _ (hK _)

/-! ## The tree -/

/-- **Every cut of the stage tree**: the incoming value is `Above P` and `Within (P ∪ B)`
for the snapshot `(P, B)` at the cut, and `allSupports k P B` is in the path family of
every leaf below. -/
theorem tree_snap (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n),
      SInv p k st0 (tree Eset U k family query sat fuel st0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st0
    unfold tree
    exact SInv.cutLeaf _ _
  | succ fuel ih =>
    intro st0
    unfold tree
    refine starBlock_snap Eset true (fun sA => endBlock_snap (fun st => ?_) sA) _ st0
    cases hcand : candidate Eset U st family 0 with
    | none => exact SInv.cutLeaf _ _
    | some r =>
      obtain ⟨i, J⟩ := r
      dsimp only
      refine SInv.relabel (st' := { st with log := .stage i :: st.log }) rfl rfl ⟨[_], rfl⟩ ?_
      refine commit_snap (fun sC => endBlock_snap (fun st1 => ?_) sC) _ _
      refine starBlock_snap Eset false (fun sS => endBlock_snap (fun st2 => ?_) sS) _ st1
      refine testBlock_snap Eset (fun sT => endBlock_snap (fun st3 => ?_) sT) _ st2
      by_cases hdec : Decided Eset U st3 J
      · simp only [hdec, ↓reduceIte]
        exact SInv.cutLeaf _ _
      · simp only [hdec, ↓reduceIte]
        exact SInv.relabel
          (st' := { st3 with stage := st3.stage + 1, processed := J :: st3.processed })
          rfl rfl ⟨[], rfl⟩ (ih _)

/-- **At the root**, with value `1`: `CutOK` at every cut of `Stage.root` under `mcut k`. -/
theorem root_snap (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtCuts (mcut k) (CutOK p k) (1 : Poly p (E m n)) (root Eset U k family query sat) :=
  (tree_snap Eset U family query sat (k+1) ⟨∅, ∅, 0, [], []⟩).1 1 above_one (within_one _)

/-- What `CutOK` gives at one cut: `Tails` from `X_T ≡ 0` on the snapshot's own supports
(`tails_of_supports`).  The family is the one `CutOK` places in every leaf's path family. -/
theorem CutOK.tails {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    {v : Alg (ZMod p) m n} {D : ℕ} {acc : Poly p (E m n)} {t : TTree m n (Label m n)}
    (h : CutOK p k acc t)
    (hF : ∀ P B, Leaves (fun x => allSupports k P B ⊆ pathFamily k x.2) t →
      ∀ T ∈ allSupports k P B, ZeroAt S v (2*T.card) (rename x (mon T))) :
    Tails S x v k D (table acc) := by
  obtain ⟨P, B, ha, hz, hl⟩ := h
  exact tails_of_supports ha hz (hF P B hl)

end TheoremP.Mobius.Stage
