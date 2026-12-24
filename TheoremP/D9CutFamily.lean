module

public import TheoremP.D9LeafInv
public import TheoremP.D9Snapshots

@[expose] public section

/-!
# Every cut of the stage tree lies in the global support family (H2)

HELD (H10). Second Lean seat, P vs NP team. Built on the companion reader's `treeS` and
`globalFamily` (`D9Stage.lean`), which list the `(P, B)` of every cut node of `Stage.root`.

* `root_cuts`: along `Stage.root` under `mcut k`, the value entering every cut is `Above P` and
  `Within (P ∪ B)` for some `(P, B)` in the list `treeS … (k+1) ⟨∅, ∅, 0, [], []⟩`.
* `allSupports_sub_globalFamily`, `root_cuts_family`: hence, at every cut, `allSupports k P B ⊆ globalFamily`, the hypothesis
  of `tails_of_family`.

The induction mirrors the blocks against a fixed target list `G`, carrying the leaf invariant
`LInv` of `D9LeafInv` (`sX`, `sSub`, `sCut`).
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage

variable {m n p : ℕ} [Fact p.Prime]

/-- The cut condition against a target list `G`. -/
def CutIn (G : CutList m n) (acc : Poly p (E m n)) (_ : TTree m n (Label m n)) : Prop :=
  ∃ P B, Above P acc ∧ Within (P ∪ B) acc ∧ (P, B) ∈ G

section Cuts
variable (Eset U : Finset (E m n)) (k : ℕ) (G : CutList m n)

/-- Continuations whose cut list lies in `G` and whose cuts satisfy `CutIn G`. -/
def KCut (K : State m n → TTree m n (Label m n)) (KS : State m n → CutList m n) : Prop :=
  ∀ st (acc : Poly p (E m n)), LInv k st.P st.B acc → (∀ s ∈ KS st, s ∈ G) →
    TTree.AtCuts (TTree.mcut k) (CutIn (p := p) G) acc (K st)

lemma commit_cut {K KS} (hK : KCut (p := p) k G K KS) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      (∀ s ∈ commitS es st KS, s ∈ G) →
      TTree.AtCuts (TTree.mcut k) (CutIn (p := p) G) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc h hG; exact hK st acc h hG
  | cons e es ih =>
    intro st acc h hG
    by_cases he : e ∈ st.P
    · simp only [commit, commitS, he, ite_true] at hG ⊢; exact ih st acc h hG
    · simp only [commit, commitS, he, ite_false] at hG ⊢
      exact ih { st with P := insert e st.P, log := .commit e :: st.log } (X e * acc)
        (sX h e) hG

lemma starBlock_cut {K KS} (hK : KCut (p := p) k G K KS) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      (∀ s ∈ starBlockS Eset isSat ws st KS, s ∈ G) →
      TTree.AtCuts (TTree.mcut k) (CutIn (p := p) G) acc (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st acc h hG; exact hK st acc h hG
  | cons w ws ih =>
    intro st acc h hG
    by_cases hf : FreeV st.P w
    · simp only [starBlock, starBlockS, hf, ite_true] at hG ⊢
      intro e he
      have hGe := fun s hs => hG s (List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, hs⟩)
      dsimp only at hGe ⊢
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [h1, h2, not_false_eq_true, and_self, ite_true] at hGe ⊢
          refine ⟨⟨insert e st.P, st.B, (sX h e).1, (sX h e).2.1, hGe _ (by simp)⟩, trivial⟩
        · simp only [h1, h2, not_false_eq_true, and_self, ite_true, ite_false] at hGe ⊢
          exact ih _ (X e * acc) (sX h e) hGe
      · simp only [h1, ite_false]
        trivial
    · simp only [starBlock, starBlockS, hf, ite_false] at hG ⊢; exact ih st acc h hG

lemma testBlock_cut {K KS} (hK : KCut (p := p) k G K KS) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), LInv k st.P st.B acc →
      (∀ s ∈ testBlockS Eset k es st KS, s ∈ G) →
      TTree.AtCuts (TTree.mcut k) (CutIn (p := p) G) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h hG; exact hK st acc h hG
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), LInv k st'.P st'.B acc' →
        (∀ s ∈ (st'.P, st'.B) :: (if k ≤ st'.P.card then [] else
          testBlockS Eset k es { st' with log := .cut st'.P st'.B :: st'.log } KS), s ∈ G) →
        TTree.AtCuts (TTree.mcut k) (CutIn (p := p) G) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h' hG'
      refine ⟨⟨st'.P, st'.B, h'.1, h'.2.1, hG' _ List.mem_cons_self⟩, ?_⟩
      by_cases hk : k ≤ st'.P.card
      · simp only [hk, ite_true]; trivial
      · simp only [hk, ite_false] at hG' ⊢
        exact ih _ _ (sCut h') fun s hs => hG' s (List.mem_cons_of_mem _ hs)
    intro st acc h hG
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, testBlockS, h1, ite_true] at hG ⊢; exact ih st acc h hG
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, testBlockS, h1, h2, ite_true, ite_false] at hG ⊢
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc)
        (sX h e) hG
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, testBlockS, h1, h2, h3, ite_true, ite_false] at hG ⊢
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (sSub h e) hG
    · simp only [testBlock, testBlockS, h1, h2, h3, ite_false] at hG ⊢
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        (sSub h e) fun s hs => hG s (List.mem_append_left _ hs),
        hnext { st with P := insert e st.P, log := .present e :: st.log } (X e * acc)
        (sX h e) fun s hs => hG s (List.mem_append_right _ hs)⟩

lemma endBlock_cut {K KS} (hK : KCut (p := p) k G K KS) :
    KCut (p := p) k G (endBlock k K) (endBlockS k KS) := by
  intro st acc h hG
  simp only [endBlock, endBlockS] at hG ⊢
  refine ⟨⟨st.P, st.B, h.1, h.2.1, hG _ List.mem_cons_self⟩, ?_⟩
  by_cases hk : k ≤ st.P.card
  · simp only [hk, ite_true]; trivial
  · simp only [hk, ite_false] at hG ⊢
    exact hK _ _ (sCut h) fun s hs => hG s (List.mem_cons_of_mem _ hs)

lemma tree_cut (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KCut (p := p) k G (tree Eset U k family query sat fuel)
      (treeS Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h hG
    simp only [tree, treeS] at hG ⊢
    exact ⟨⟨st.P, st.B, h.1, h.2.1, hG _ List.mem_cons_self⟩, trivial⟩
  | succ fuel ih =>
    intro st acc h hG
    simp only [tree, treeS] at hG ⊢
    refine starBlock_cut Eset k G (endBlock_cut k G ?_) true _ st acc h hG
    intro st1 acc1 h1 hG1
    beta_reduce at hG1 ⊢
    rcases hc : candidate Eset U st1 family 0 with _ | ⟨i, J⟩
    · simp only [hc] at hG1 ⊢
      exact ⟨⟨st1.P, st1.B, h1.1, h1.2.1, hG1 _ List.mem_cons_self⟩, trivial⟩
    · simp only [hc] at hG1 ⊢
      refine commit_cut k G (endBlock_cut k G ?_) _ _ _ h1 hG1
      intro st2 acc2 h2 hG2
      refine starBlock_cut Eset k G (endBlock_cut k G ?_) false _ st2 acc2 h2 hG2
      intro st3 acc3 h3 hG3
      refine testBlock_cut Eset k G (endBlock_cut k G ?_) _ st3 acc3 h3 hG3
      intro st4 acc4 h4 hG4
      beta_reduce at hG4 ⊢
      by_cases hd : Decided Eset U st4 J
      · simp only [hd, ite_true] at hG4 ⊢
        exact ⟨⟨st4.P, st4.B, h4.1, h4.2.1, hG4 _ List.mem_cons_self⟩, trivial⟩
      · simp only [hd, ite_false] at hG4 ⊢
        exact ih _ _ h4 hG4

/-- **Every cut of the root is in the root's cut list.** -/
theorem root_cuts (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    TTree.AtCuts (TTree.mcut k)
      (CutIn (p := p) (treeS Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩))
      (1 : Poly p (E m n)) (root Eset U k family query sat) :=
  tree_cut Eset U k _ family query sat (k+1) _ 1
    ⟨above_one, within_one _, fun c hc => by simp at hc⟩ fun _ hs => hs

end Cuts

lemma allSupports_sub_globalFamily {Eset U : Finset (E m n)} {k : ℕ} {family : List (Term m n)}
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    {P B : Finset (E m n)}
    (h : (P, B) ∈ treeS Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩) :
    allSupports k P B ⊆ globalFamily Eset U k family query sat := by
  unfold globalFamily
  generalize treeS Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩ = L at h
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- **H2's support condition at every cut**: the value entering each cut of `root` is `Above P`
and `Within (P ∪ B)` with `allSupports k P B ⊆ globalFamily`, which is what `tails_of_family`
needs. -/
theorem root_cuts_family (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    TTree.AtCuts (TTree.mcut k)
      (fun (acc : Poly p (E m n)) (_ : TTree m n (Label m n)) => ∃ P B, Above P acc ∧
        Within (P ∪ B) acc ∧ allSupports k P B ⊆ globalFamily Eset U k family query sat)
      1 (root Eset U k family query sat) := by
  have h := root_cuts (p := p) Eset U k family query sat
  revert h
  generalize (1 : Poly p (E m n)) = acc
  generalize root Eset U k family query sat = t
  intro h
  induction t generalizing acc with
  | leaf a => trivial
  | dead => trivial
  | test e t0 t1 ih0 ih1 => exact ⟨ih0 _ h.1, ih1 _ h.2⟩
  | star w c ih => intro e he; exact ih e _ (h e he)
  | force e t ih => exact ih _ h
  | absent e t ih => exact ih _ h
  | cut t ih =>
    obtain ⟨⟨P, B, ha, hw, hm⟩, h2⟩ := h
    exact ⟨⟨P, B, ha, hw, allSupports_sub_globalFamily hm⟩, ih _ h2⟩

/-! ## Every leaf's state is a cut snapshot -/

/-- A leaf whose `(P, B)` is in the target list. -/
def LeafIn (G : CutList m n) (l : Label m n) (_ : Poly p (E m n)) : Prop := (l.2.P, l.2.B) ∈ G

section LeafS
variable (Eset U : Finset (E m n)) (k : ℕ) (G : CutList m n)

def KLeaf (K : State m n → TTree m n (Label m n)) (KS : State m n → CutList m n) : Prop :=
  ∀ st (acc : Poly p (E m n)), (∀ s ∈ KS st, s ∈ G) →
    AtLeaves (TTree.mcut k) (LeafIn (p := p) G) acc (K st)

lemma commit_leafIn {K KS} (hK : KLeaf (p := p) k G K KS) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), (∀ s ∈ commitS es st KS, s ∈ G) →
      AtLeaves (TTree.mcut k) (LeafIn (p := p) G) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc hG; exact hK st acc hG
  | cons e es ih =>
    intro st acc hG
    by_cases he : e ∈ st.P
    · simp only [commit, commitS, he, ite_true] at hG ⊢; exact ih st acc hG
    · simp only [commit, commitS, he, ite_false] at hG ⊢
      exact ih { st with P := insert e st.P, log := .commit e :: st.log } (X e * acc) hG

lemma starBlock_leafIn {K KS} (hK : KLeaf (p := p) k G K KS) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)),
      (∀ s ∈ starBlockS Eset isSat ws st KS, s ∈ G) →
      AtLeaves (TTree.mcut k) (LeafIn (p := p) G) acc (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st acc hG; exact hK st acc hG
  | cons w ws ih =>
    intro st acc hG
    by_cases hf : FreeV st.P w
    · simp only [starBlock, starBlockS, hf, ite_true] at hG ⊢
      intro e he
      have hGe := fun s hs => hG s (List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, hs⟩)
      dsimp only at hGe ⊢
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [h1, h2, not_false_eq_true, and_self, ite_true] at hGe ⊢
          exact hGe _ (by simp)
        · simp only [h1, h2, not_false_eq_true, and_self, ite_true, ite_false] at hGe ⊢
          exact ih _ (X e * acc) hGe
      · simp only [h1, ite_false]
        trivial
    · simp only [starBlock, starBlockS, hf, ite_false] at hG ⊢; exact ih st acc hG

lemma testBlock_leafIn {K KS} (hK : KLeaf (p := p) k G K KS) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)),
      (∀ s ∈ testBlockS Eset k es st KS, s ∈ G) →
      AtLeaves (TTree.mcut k) (LeafIn (p := p) G) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc hG; exact hK st acc hG
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)),
        (∀ s ∈ (st'.P, st'.B) :: (if k ≤ st'.P.card then [] else
          testBlockS Eset k es { st' with log := .cut st'.P st'.B :: st'.log } KS), s ∈ G) →
        AtLeaves (TTree.mcut k) (LeafIn (p := p) G) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' hG'
      show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc') _
      by_cases hk : k ≤ st'.P.card
      · simp only [hk, ite_true]; exact hG' _ List.mem_cons_self
      · simp only [hk, ite_false] at hG' ⊢
        exact ih _ _ fun s hs => hG' s (List.mem_cons_of_mem _ hs)
    intro st acc hG
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, testBlockS, h1, ite_true] at hG ⊢; exact ih st acc hG
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, testBlockS, h1, h2, ite_true, ite_false] at hG ⊢
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc) hG
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, testBlockS, h1, h2, h3, ite_true, ite_false] at hG ⊢
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc) hG
    · simp only [testBlock, testBlockS, h1, h2, h3, ite_false] at hG ⊢
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
        fun s hs => hG s (List.mem_append_left _ hs),
        hnext { st with P := insert e st.P, log := .present e :: st.log } (X e * acc)
        fun s hs => hG s (List.mem_append_right _ hs)⟩

lemma endBlock_leafIn {K KS} (hK : KLeaf (p := p) k G K KS) :
    KLeaf (p := p) k G (endBlock k K) (endBlockS k KS) := by
  intro st acc hG
  simp only [endBlock, endBlockS] at hG ⊢
  show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc) _
  by_cases hk : k ≤ st.P.card
  · simp only [hk, ite_true]; exact hG _ List.mem_cons_self
  · simp only [hk, ite_false] at hG ⊢
    exact hK _ _ fun s hs => hG s (List.mem_cons_of_mem _ hs)

lemma tree_leafIn (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KLeaf (p := p) k G (tree Eset U k family query sat fuel)
      (treeS Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc hG
    simp only [tree, treeS] at hG ⊢
    exact hG _ List.mem_cons_self
  | succ fuel ih =>
    intro st acc hG
    simp only [tree, treeS] at hG ⊢
    refine starBlock_leafIn Eset k G (endBlock_leafIn k G ?_) true _ st acc hG
    intro st1 acc1 hG1
    beta_reduce at hG1 ⊢
    rcases hc : candidate Eset U st1 family 0 with _ | ⟨i, J⟩
    · simp only [hc] at hG1 ⊢
      exact hG1 _ List.mem_cons_self
    · simp only [hc] at hG1 ⊢
      refine commit_leafIn k G (endBlock_leafIn k G ?_) _ _ _ hG1
      intro st2 acc2 hG2
      refine starBlock_leafIn Eset k G (endBlock_leafIn k G ?_) false _ st2 acc2 hG2
      intro st3 acc3 hG3
      refine testBlock_leafIn Eset k G (endBlock_leafIn k G ?_) _ st3 acc3 hG3
      intro st4 acc4 hG4
      beta_reduce at hG4 ⊢
      by_cases hd : Decided Eset U st4 J
      · simp only [hd, ite_true] at hG4 ⊢
        exact hG4 _ List.mem_cons_self
      · simp only [hd, ite_false] at hG4 ⊢
        exact ih _ _ hG4

end LeafS

/-- **Every leaf's allSupports lies in `globalFamily`**: each leaf's `(P, B)` is the snapshot
of the cut right above it. So the tails at success and discarded leaves follow from the tails
on `globalFamily`. -/
theorem root_leaves_family (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      allSupports k l.2.P l.2.B ⊆ globalFamily Eset U k family query sat)
      1 (root Eset U k family query sat) :=
  AtLeaves.mono _ (fun _ _ h => allSupports_sub_globalFamily h) _ _
    (tree_leafIn Eset U k _ family query sat (k+1) _ 1 fun _ hs => hs)

end TheoremP.Mobius.Leaves
