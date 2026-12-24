module

public import TheoremP.D9LeafInv
public import TheoremP.D9StageInv

@[expose] public section

/-!
# What the leaf labels of the stage tree certify (for `succ`/`rest` of `hf_of_leaves`)

HELD (H10). Second Lean seat, P vs NP team.

* `cand_some`, `cand_none`: the first eligible term, and no eligible term.
* `LabelOK`: a `success j` leaf has `family[j] = J` with `J` decided at the leaf and every
  earlier term ineligible at the leaf; a `failure` leaf has every term ineligible at the leaf.
* `root_labels`: every leaf of `Stage.root` satisfies `LabelOK` (ineligibility only grows with
  `P`, `eligible_mono`).
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage

variable {m n p : ℕ} [Fact p.Prime]

section Cand
variable (Eset U : Finset (E m n))

lemma cand_some (st : State m n) :
    ∀ (L : List (Term m n)) (i0 i : ℕ) (J : Term m n), candidate Eset U st L i0 = some (i, J) →
      i0 ≤ i ∧ L[i - i0]? = some J ∧ Eligible Eset U st J ∧
        ∀ j, i0 ≤ j → j < i → ∀ J', L[j - i0]? = some J' → ¬ Eligible Eset U st J' := by
  intro L
  induction L with
  | nil => intro i0 i J h; simp [candidate] at h
  | cons J₀ L ih =>
    intro i0 i J h
    by_cases hE : Eligible Eset U st J₀
    · simp only [candidate, hE, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨le_rfl, by simp, hE, fun j h1 h2 => absurd h2 (by omega)⟩
    · simp only [candidate, hE, ite_false] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (i0+1) i J h
      refine ⟨by omega, ?_, h3, fun j hj1 hj2 J' hJ' => ?_⟩
      · rw [show i - i0 = (i - (i0+1)) + 1 by omega]; simpa using h2
      · by_cases hj : j = i0
        · subst hj; simp at hJ'; subst hJ'; exact hE
        · exact h4 j (by omega) hj2 J' (by
            rw [show j - i0 = (j - (i0+1)) + 1 by omega] at hJ'; simpa using hJ')

lemma cand_none (st : State m n) :
    ∀ (L : List (Term m n)) (i0 : ℕ), candidate Eset U st L i0 = none →
      ∀ J ∈ L, ¬ Eligible Eset U st J := by
  intro L
  induction L with
  | nil => intro _ _ J hJ; simp at hJ
  | cons J₀ L ih =>
    intro i0 h J hJ
    by_cases hE : Eligible Eset U st J₀
    · simp [candidate, hE] at h
    · simp only [candidate, hE, ite_false] at h
      rcases List.mem_cons.1 hJ with rfl | hJ
      · exact hE
      · exact ih (i0+1) h J hJ

/-- Eligibility only depends on `P`, and ineligibility persists as `P` grows. -/
lemma ineligible_mono {st st' : State m n} (hP : st.P ⊆ st'.P) {J : Term m n}
    (h : ¬ Eligible Eset U st J) : ¬ Eligible Eset U st' J := by
  intro ⟨h1, h2, h3⟩
  apply h
  refine ⟨h1, fun e he hb => h2 e he ⟨hP hb.1, hb.2⟩, ?_⟩
  exact Finset.disjoint_of_subset_right hP h3

end Cand

section Labels
variable (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))

/-- What a leaf label certifies about its state. -/
def LabelOK (a : Label m n) : Prop :=
  (∀ j, a.1 = .success j → ∃ J, family[j]? = some J ∧ Decided Eset U a.2 J ∧
      (∀ c ∈ J.C, c ∈ a.2.P ∪ a.2.B) ∧
      ∀ j' < j, ∀ J', family[j']? = some J' → ¬ Eligible Eset U a.2 J') ∧
  (a.1 = .failure → ∀ J ∈ family, ¬ Eligible Eset U a.2 J) ∧
  (a.1 = .discarded → ∃ e ∈ a.2.P, e ∈ a.2.B)

/-- Continuations certifying `LabelOK`, from states satisfying a `P`-monotone `R`. -/
def KLab (R : State m n → Prop) (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), R st →
    AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc (K st)

variable {Eset U k family}

lemma labelOK_cut (st : State m n) : LabelOK Eset U family (.cutoff, st) :=
  ⟨fun j h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩

lemma labelOK_disc (st : State m n) {e : E m n} (hP : e ∈ st.P) (hB : e ∈ st.B) :
    LabelOK Eset U family (.discarded, st) :=
  ⟨fun j h => by simp at h, fun h => by simp at h, fun _ => ⟨e, hP, hB⟩⟩

variable {R : State m n → Prop}
  (hR : ∀ st st' : State m n, st.P ⊆ st'.P → st.B ⊆ st'.B → R st → R st')
include hR

lemma commit_lab {K} (hK : KLab (p := p) Eset U k family R K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), R st →
      AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    intro st acc h
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st acc h
    · simp only [commit, he, ite_false]
      exact ih { st with P := insert e st.P, log := .commit e :: st.log } _
        (hR st _ (subset_insert _ _) subset_rfl h)

lemma starBlock_lab {K} (hK : KLab (p := p) Eset U k family R K) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)), R st →
      AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc
        (starBlock Eset isSat ws st K) := by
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
        | exact labelOK_disc _ (mem_insert_self _ _) (by assumption)
        | exact ih _ _ (hR st _ (subset_insert _ _) subset_rfl h)
    · simp only [starBlock, hf, ite_false]; exact ih st acc h

lemma testBlock_lab {K} (hK : KLab (p := p) Eset U k family R K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), R st →
      AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc
        (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h; exact hK st acc h
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), R st' →
        AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h'
      show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc') _
      split_ifs
      · exact labelOK_cut _
      · exact ih _ _ (hR st' _ subset_rfl subset_rfl h')
    intro st acc h
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st acc h
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } _
        (hR st _ (subset_insert _ _) subset_rfl h)
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } _
        (hR st _ subset_rfl (subset_insert _ _) h)
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } _
        (hR st _ subset_rfl (subset_insert _ _) h), hnext { st with P := insert e st.P, log := .present e :: st.log } _
        (hR st _ (subset_insert _ _) subset_rfl h)⟩


/-- The test block covers its list: at the continuation, every tested edge is in `P ∪ B`. -/
lemma testBlock_cover (L₀ : List (E m n)) {K}
    (hK : KLab (p := p) Eset U k family (fun st => R st ∧ ∀ e ∈ L₀, e ∈ st.P ∪ st.B) K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)), R st →
      (∀ e ∈ L₀, e ∉ es → e ∈ st.P ∪ st.B) →
      AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc
        (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc h hc; exact hK st acc ⟨h, fun e he => hc e he (by simp)⟩
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)), R st' →
        (∀ e ∈ L₀, e ∉ es → e ∈ st'.P ∪ st'.B) →
        AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc' h' hc'
      show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc') _
      split_ifs
      · exact labelOK_cut _
      · exact ih _ _ (hR st' _ subset_rfl subset_rfl h') hc'
    have ext : ∀ (st : State m n) (P' B' : Finset (E m n)), st.P ⊆ P' → st.B ⊆ B' →
        e ∈ P' ∪ B' → (∀ c ∈ L₀, c ∉ e :: es → c ∈ st.P ∪ st.B) →
        ∀ c ∈ L₀, c ∉ es → c ∈ P' ∪ B' := by
      intro st P' B' hP hB he hc c hcL hces
      by_cases hce : c = e
      · subst hce; exact he
      · have := hc c hcL (by simp [hce, hces])
        rcases mem_union.1 this with h | h
        · exact mem_union_left _ (hP h)
        · exact mem_union_right _ (hB h)
    intro st acc h hc
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]
      exact ih st acc h (ext st st.P st.B subset_rfl subset_rfl (by
        rcases h1 with h1 | h1
        · exact mem_union_left _ h1
        · exact mem_union_right _ h1) hc)
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } _
        (hR st _ (subset_insert _ _) subset_rfl h)
        (ext st _ _ (subset_insert _ _) subset_rfl (mem_union_left _ (mem_insert_self _ _)) hc)
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } _
        (hR st _ subset_rfl (subset_insert _ _) h)
        (ext st _ _ subset_rfl (subset_insert _ _) (mem_union_right _ (mem_insert_self _ _)) hc)
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } _
        (hR st _ subset_rfl (subset_insert _ _) h)
        (ext st _ _ subset_rfl (subset_insert _ _) (mem_union_right _ (mem_insert_self _ _)) hc),
        hnext { st with P := insert e st.P, log := .present e :: st.log } _
        (hR st _ (subset_insert _ _) subset_rfl h)
        (ext st _ _ (subset_insert _ _) subset_rfl (mem_union_left _ (mem_insert_self _ _)) hc)⟩

lemma endBlock_lab {K} (hK : KLab (p := p) Eset U k family R K) :
    KLab (p := p) Eset U k family R (endBlock k K) := by
  intro st acc h
  unfold endBlock
  dsimp only
  show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc) _
  split_ifs
  · exact labelOK_cut _
  · exact hK _ _ (hR st _ subset_rfl subset_rfl h)

end Labels

variable (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))

lemma tree_lab (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KLab (p := p) Eset U k family (fun _ => True)
      (tree Eset U k family query sat fuel) := by
  have hT : ∀ st st' : State m n, st.P ⊆ st'.P → st.B ⊆ st'.B → True → True :=
    fun _ _ _ _ _ => trivial
  intro fuel
  induction fuel with
  | zero =>
    intro st acc _
    simp only [tree]
    show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc) _
    split_ifs
    · exact labelOK_cut _
    · exact ⟨fun j h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  | succ fuel ih =>
    intro st acc _
    simp only [tree]
    refine starBlock_lab hT (endBlock_lab hT ?_) true _ st acc trivial
    intro st1 acc1 _
    beta_reduce
    rcases hc : candidate Eset U st1 family 0 with _ | ⟨i, J⟩
    · simp only [hc]
      exact ⟨fun j h => by simp at h, fun _ => cand_none Eset U st1 family 0 hc,
        fun h => by simp at h⟩
    · simp only [hc]
      obtain ⟨-, hJ, -, hprev⟩ := cand_some Eset U st1 family 0 i J hc
      simp only [Nat.sub_zero] at hJ
      let R : State m n → Prop := fun st => st1.P ⊆ st.P
      have hR : ∀ st st' : State m n, st.P ⊆ st'.P → st.B ⊆ st'.B → R st → R st' :=
        fun _ _ h1 _ h2 => h2.trans h1
      let R4 : State m n → Prop := fun st => R st ∧ ∀ e ∈ J.C.toList, e ∈ st.P ∪ st.B
      have hR4 : ∀ st st' : State m n, st.P ⊆ st'.P → st.B ⊆ st'.B → R4 st → R4 st' := by
        intro st st' h1 h2 h
        refine ⟨h.1.trans h1, fun e he => ?_⟩
        rcases mem_union.1 (h.2 e he) with h' | h'
        · exact mem_union_left _ (h1 h')
        · exact mem_union_right _ (h2 h')
      refine commit_lab hR (endBlock_lab hR ?_) _ _ _ (subset_rfl : R { st1 with log := _ })
      intro st2 acc2 h2
      refine starBlock_lab hR (endBlock_lab hR ?_) false _ st2 acc2 h2
      intro st3 acc3 h3
      refine testBlock_cover hR J.C.toList (endBlock_lab hR4 ?_) _ st3 acc3 h3
        (fun e he hn => absurd he hn)
      intro st4 acc4 h4
      beta_reduce
      by_cases hd : Decided Eset U st4 J
      · simp only [hd, ite_true]
        refine ⟨fun j hj => ?_, fun h => by simp at h, fun h => by simp at h⟩
        simp only [Outcome.success.injEq] at hj
        subst hj
        exact ⟨J, hJ, hd, fun c hc => h4.2 c (Finset.mem_toList.2 hc), fun j' hj' J' hJ' =>
          ineligible_mono Eset U h4.1 (hprev j' (Nat.zero_le _) hj' J' (by simpa using hJ'))⟩
      · simp only [hd, ite_false]
        exact ih _ _ trivial

/-- **Every leaf of the stage tree certifies its label.** -/
theorem root_labels (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun a _ => LabelOK Eset U family a) (1 : Poly p (E m n))
      (root Eset U k family query sat) :=
  tree_lab Eset U k family query sat (k+1) _ 1 trivial

/-! ## Degree of the leaf values: every leaf sits right below a cut -/

section Deg
variable (k : ℕ)

/-- Leaf values have degree `≤ k`. -/
def DegOK (_ : Label m n) (P : Poly p (E m n)) : Prop := P.totalDegree ≤ k

lemma mcut_deg (acc : Poly p (E m n)) : (TTree.mcut k acc).totalDegree ≤ k :=
  (trunc_degree _ k).trans (Nat.sub_le _ _)

/-- Continuations all of whose leaves have value degree `≤ k`. -/
def KDeg (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), AtLeaves (TTree.mcut k) (DegOK (p := p) k) acc (K st)

variable {Eset U : Finset (E m n)}

lemma commit_deg {K : State m n → TTree m n (Label m n)} (hK : KDeg (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)),
      AtLeaves (TTree.mcut k) (DegOK (p := p) k) acc (commit es st K) := by
  intro es
  induction es with
  | nil => intro st acc; exact hK st acc
  | cons e es ih =>
    intro st acc
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st acc
    · simp only [commit, he, ite_false]; exact ih _ _

lemma starBlock_deg {K : State m n → TTree m n (Label m n)} (hK : KDeg (p := p) k K) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) st (acc : Poly p (E m n)),
      AtLeaves (TTree.mcut k) (DegOK (p := p) k) acc (starBlock Eset isSat ws st K) := by
  intro ws
  induction ws with
  | nil => intro st acc; exact hK st acc
  | cons w ws ih =>
    intro st acc
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      intro e _
      dsimp only
      split_ifs
      all_goals first
        | trivial
        | exact mcut_deg k _
        | exact ih _ _
    · simp only [starBlock, hf, ite_false]; exact ih st acc

lemma testBlock_deg {K : State m n → TTree m n (Label m n)} (hK : KDeg (p := p) k K) :
    ∀ (es : List (E m n)) st (acc : Poly p (E m n)),
      AtLeaves (TTree.mcut k) (DegOK (p := p) k) acc (testBlock Eset k es st K) := by
  intro es
  induction es with
  | nil => intro st acc; exact hK st acc
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)),
        AtLeaves (TTree.mcut k) (DegOK (p := p) k) acc'
          (.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc'
      show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc') _
      split_ifs
      · exact mcut_deg k _
      · exact ih _ _
    intro st acc
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st acc
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      exact hnext { st with P := insert e st.P, log := .force e :: st.log } _
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } _
    · simp only [testBlock, h1, h2, h3, ite_false]
      exact ⟨hnext { st with B := insert e st.B, log := .absent e :: st.log } _,
        hnext { st with P := insert e st.P, log := .present e :: st.log } _⟩

lemma endBlock_deg {K : State m n → TTree m n (Label m n)} (hK : KDeg (p := p) k K) : KDeg (p := p) k (endBlock k K) := by
  intro st acc
  unfold endBlock
  dsimp only
  show AtLeaves (TTree.mcut k) _ (TTree.mcut k acc) _
  split_ifs
  · exact mcut_deg k _
  · exact hK _ _


lemma tree_deg (Eset U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) :
    ∀ fuel, KDeg (p := p) k (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc
    simp only [tree]
    exact mcut_deg k acc
  | succ fuel ih =>
    intro st acc
    simp only [tree]
    refine starBlock_deg k (endBlock_deg k ?_) true _ st acc
    intro st1 acc1
    beta_reduce
    rcases hc : candidate Eset U st1 family 0 with _ | ⟨i, J⟩
    · exact mcut_deg k acc1
    · refine commit_deg k (endBlock_deg k ?_) _ _ _
      intro st2 acc2
      refine starBlock_deg k (endBlock_deg k ?_) false _ st2 acc2
      intro st3 acc3
      refine testBlock_deg k (endBlock_deg k ?_) _ st3 acc3
      intro st4 acc4
      beta_reduce
      split_ifs
      · exact mcut_deg k acc4
      · exact ih _ _

/-- **Every leaf value of the stage tree has degree `≤ k`**: each leaf sits right below a cut
(`mcut k` has degree `≤ k − 1`). No block-height bound is needed for the leaves. -/
theorem root_deg (Eset U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (DegOK (p := p) k) (1 : Poly p (E m n))
      (root Eset U k family query sat) :=
  tree_deg k Eset U family query sat (k+1) _ 1

end Deg

/-! ## `succ` of `hf_of_leaves` for a singleton family -/

lemma AtLeaves.imp3 {α : Type} {q : Poly p (E m n) → Poly p (E m n)}
    {Q1 Q2 Q3 Q4 : α → Poly p (E m n) → Prop} (h : ∀ a P, Q1 a P → Q2 a P → Q3 a P → Q4 a P)
    (t : TTree m n α) : ∀ acc, AtLeaves q Q1 acc t → AtLeaves q Q2 acc t →
      AtLeaves q Q3 acc t → AtLeaves q Q4 acc t := by
  induction t with
  | leaf a => intro acc h1 h2 h3; exact h _ _ h1 h2 h3
  | dead => intro _ _ _ _; trivial
  | test e t0 t1 ih0 ih1 =>
    intro acc h1 h2 h3; exact ⟨ih0 _ h1.1 h2.1 h3.1, ih1 _ h1.2 h2.2 h3.2⟩
  | star w c ih => intro acc h1 h2 h3 e he; exact ih e _ (h1 e he) (h2 e he) (h3 e he)
  | force e t ih => intro acc h1 h2 h3; exact ih _ h1 h2 h3
  | absent e t ih => intro acc h1 h2 h3; exact ih _ h1 h2 h3
  | cut t ih => intro acc h1 h2 h3; exact ih _ h1 h2 h3

/-- **The winner is active**: at every success-`j` leaf of `root Eset U k family …` with
`family[j]? = some J`, the winner is `Decided` there and `en_U J = 1`. -/
theorem winner_active (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (j : ℕ) (J : Term m n) (hJ : family[j]? = some J)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) => l.1 = .success j →
      Decided Eset U l.2 J ∧ enU (p := p) U J = 1) 1 (root Eset U k family query sat) := by
  refine AtLeaves.mono _ (fun l _ h hs => ?_) _ _ (root_labels (p := p) Eset U k family query sat)
  obtain ⟨J', hJ', hdec, -, -⟩ := h.1 j hs
  rw [hJ, Option.some.injEq] at hJ'
  subst hJ'
  exact ⟨hdec, enU_of_decided hdec⟩

/-- **The winner's leaf fact, for any family.** At a success-`j` leaf of
`root Eset U k family …` whose winner is `J = family[j]`, the winner is active
(`Decided ⇒ en_U J = 1`) and the leaf value satisfies `X_E·(1 − ℓ_J)·acc ≡ 0` (via `c_half`).
`singleton_succ` is the case `family = [J]`, `j = 0`. -/
theorem winner_succ {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (j : ℕ) (J : Term m n) (hJ : family[j]? = some J)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {D r₀ a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀) (fit : 2*D + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) _ => l.1 = .success j →
      ∀ T ∈ allSupports k l.2.P l.2.B, Graded.ZeroAt S v (2*T.card) (rename x (mon T)))
      (1 : Poly p (E m n)) (root Eset U k family query sat))
    (hd : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) => l.1 = .success j →
      (P * diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n)) (root Eset U k family query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) j l = 0 ∨
      Graded.ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k family query sat) := by
  have hL := root_labels (p := p) Eset U k family query sat
  have hI := root_inv2 (p := p) Eset U k family query sat
  have h12 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ (l.1 = .success j → ∀ T ∈ allSupports k l.2.P l.2.B,
        Graded.ZeroAt S v (2*T.card) (rename x (mon T))))
    (fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) _ _ hL hI hF
  refine AtLeaves.imp3 (Q1 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ (l.1 = .success j → ∀ T ∈ allSupports k l.2.P l.2.B,
        Graded.ZeroAt S v (2*T.card) (rename x (mon T)))) (Q2 := fun (l : Label m n) P =>
      l.1 = .success j → (P * diffY J.C).totalDegree ≤ D) (Q3 := fun _ _ => True)
    (fun l P h1 h2 _ => ?_) _ _ h12 hd (AtLeaves.mono _ (fun _ _ _ => trivial) _ _ hL)
  obtain ⟨o, st⟩ := l
  by_cases hs : o = .success j
  · subst hs
    right
    obtain ⟨hlab, hinv, htail⟩ := h1
    obtain ⟨J', hJ', hdec, hcov, -⟩ := hlab.1 j rfl
    rw [hJ, Option.some.injEq] at hJ'
    subst hJ'
    have hen := enU_of_decided (p := p) hdec
    have hCB : J.C ⊆ st.B := by
      intro c hc
      rcases mem_union.1 (hcov c hc) with h | h
      · exact absurd h (Finset.disjoint_left.1 hdec.1.2.2 hc)
      · exact h
    have key := c_half (k := k) hx hinv.1.1 hinv.1.2.1 hCB (fun c hc => hinv.1.2.2 c (hCB hc))
      (htail rfl) (h2 rfl) hz fit
    rw [hen, map_one, one_mul]
    convert key using 1
    simp only [diffY, unhit, map_mul, map_sub, map_one]
    ring
  · left
    cases o with
    | success i =>
      simp only [isSuccess, succW]
      split_ifs with h
      · exact absurd (by rw [h]) hs
      · rfl
    | _ => simp [isSuccess, succW]

/-- **`succ` for the singleton tree `[J]`.** At every success leaf of `Stage.root E U k [J]`,
`X_E · (1 − en_U(J)·ℓ) · acc ≡ 0` at level `a`, with `ℓ = rename x (∏_{c∈C}(1 − X_c))`:
`en_U(J) = 1` there (`enU_of_decided`), `C ⊆ B` (every tested edge is in `P ∪ B`, none in `P`),
and the constants seat's `c_half` closes it. Named hypotheses: the tails on the success leaf's
`allSupports` and the degree of `acc · diffY C`. -/
theorem singleton_succ {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {D r₀ a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀) (fit : 2*D + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) _ => l.1 = .success 0 →
      ∀ T ∈ allSupports k l.2.P l.2.B, Graded.ZeroAt S v (2*T.card) (rename x (mon T)))
      (1 : Poly p (E m n)) (root Eset U k [J] query sat))
    (hd : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) => l.1 = .success 0 →
      (P * diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n)) (root Eset U k [J] query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) 0 l = 0 ∨
      Graded.ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k [J] query sat) :=
  winner_succ hx Eset U k [J] 0 J rfl query sat hz fit hF hd

/-- **`rest` for the singleton tree `[J]`**, in the form of `single_of_leaves` (with
`ℓ = rename x (∏_{c∈C}(1 − X_c))`). Cases by leaf: success `0` has weight `0`; success `i ≥ 1`
does not occur (`root_labels`); cutoff leaves have value `0` (`root_inv2`); failure leaves are
`hfail` (the third seat's `root_failure_zeroAt`); discarded and exhausted leaves are the named
hypothesis `hother` (tails for discarded leaves, H4; exhausted leaves are unreachable, H5). -/
theorem singleton_rest {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) {a : ℕ}
    (hfail : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      isFailure (p := p) l = 0 ∨ Graded.ZeroAt S v a (rename x (mon Eset) *
        (C (enU U J) * rename x (unhit J.C)) * rename x P)) 1 (root Eset U k [J] query sat))
    (hother : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      (l.1 = .discarded ∨ l.1 = .exhausted) → Graded.ZeroAt S v a (rename x (mon Eset) *
        (C (enU U J) * rename x (unhit J.C)) * rename x P)) 1 (root Eset U k [J] query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => (fun l => 1 - isSuccess (p := p) 0 l) l = 0 ∨
      Graded.ZeroAt S v a (rename x (mon Eset) * (C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k [J] query sat) := by
  have hL := root_labels (p := p) Eset U k [J] query sat
  have hI := root_inv2 (p := p) Eset U k [J] query sat
  have h3 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U [J] l ∧ Inv2 k l P ∧
      (isFailure (p := p) l = 0 ∨ Graded.ZeroAt S v a (rename x (mon Eset) *
        (C (enU U J) * rename x (unhit J.C)) * rename x P)))
    (fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) _ _ hL hI hfail
  refine AtLeaves.imp3 (fun l P h1 h2 _ => ?_) _ _ h3 hother
    (AtLeaves.mono _ (fun _ _ _ => (trivial : True)) _ _ hL)
  obtain ⟨hlab, hinv, hf⟩ := h1
  obtain ⟨o, st⟩ := l
  cases o with
  | success i =>
    left
    rcases i with _ | i
    · simp [isSuccess, succW]
    · obtain ⟨J', hJ', -⟩ := hlab.1 (i+1) rfl
      simp at hJ'
  | failure =>
    rcases hf with h | h
    · simp [isFailure, failW] at h
    · exact Or.inr h
  | cutoff =>
    right
    rw [hinv.2 rfl, map_zero, mul_zero]
    simp [Graded.ZeroAt]
  | exhausted => exact Or.inr (h2 (Or.inr rfl))
  | discarded => exact Or.inr (h2 (Or.inl rfl))

/-! ## `hother`: discarded and exhausted leaves -/

lemma atLeaves_of_leaves {q : Poly p (E m n) → Poly p (E m n)} {Q : Label m n → Prop} :
    ∀ (t : TTree m n (Label m n)) (acc : Poly p (E m n)), Stage.Leaves Q t →
      AtLeaves q (fun a _ => Q a) acc t
  | .leaf _, _, h => h
  | .dead, _, _ => trivial
  | .test _ s t, _, h => ⟨atLeaves_of_leaves s _ h.1, atLeaves_of_leaves t _ h.2⟩
  | .star _ f, _, h => fun e _ => atLeaves_of_leaves (f e) _ (h e)
  | .force _ t, _, h => atLeaves_of_leaves t _ h
  | .absent _ t, _, h => atLeaves_of_leaves t _ h
  | .cut t, _, h => atLeaves_of_leaves t _ h

/-- **`hother` of `singleton_rest`.** Exhausted leaves do not occur (`root_leaves`, H5). At a
discarded leaf the star answer `e` is in both `P` and `B`, so the leaf value vanishes on every
small matching (`SmallOff e k` and `Above P`), and the tails on the leaf's `allSupports` (H4,
`tails_of_supports`) give `ZeroAt` through `zeroAt_of_tails`. Named hypotheses: the tails at
discarded leaves, the degree of discarded-leaf values, and the degree of the outside factor
`X_E · en_U(J) · ℓ`. -/
theorem singleton_other {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {D r₀ a : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset) * (C (enU U J) * rename x (unhit (p := p) J.C))).totalDegree ≤ r₀)
    (fit : 2*D + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 = .discarded → ∀ T ∈ allSupports k l.2.P l.2.B,
        Graded.ZeroAt S v (2*T.card) (rename x (mon T))) 1 (root Eset U k [J] query sat))
    (hd : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      l.1 = .discarded → P.totalDegree ≤ D) 1 (root Eset U k [J] query sat)) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      (l.1 = .discarded ∨ l.1 = .exhausted) → Graded.ZeroAt S v a (rename x (mon Eset) *
        (C (enU U J) * rename x (unhit J.C)) * rename x P)) 1 (root Eset U k [J] query sat) := by
  have hL := root_labels (p := p) Eset U k [J] query sat
  have hI := root_inv2 (p := p) Eset U k [J] query sat
  have hX : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 ≠ .exhausted) (1 : Poly p (E m n)) (root Eset U k [J] query sat) :=
    AtLeaves.mono _ (fun _ _ h => h.1) _ _
      (atLeaves_of_leaves _ _ (root_leaves Eset U k [J] query sat))
  have h1 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U [J] l ∧ Inv2 k l P ∧
      l.1 ≠ .exhausted) (fun _ _ a b c => ⟨a, b, c⟩) _ _ hL hI hX
  refine AtLeaves.imp3 (fun l P h1 h2 h3 => ?_) _ _ h1 hF hd
  obtain ⟨hlab, hinv, hne⟩ := h1
  intro hcase
  rcases hcase with hdisc | hex
  · obtain ⟨e, heP, heB⟩ := hlab.2.2 hdisc
    have key := zeroAt_of_tails (k := k) (z := rename x (mon (K := ZMod p) Eset) *
        (C (enU U J) * rename x (unhit (p := p) J.C))) hx (h3 hdisc) (fun M hM hk => by
      by_cases heM : e ∈ M
      · exact hinv.1.2.2 e heB M hM hk heM
      · exact hinv.1.1 M hM fun h => heM (h heP))
      (tails_of_supports hinv.1.1 hinv.1.2.1 (h2 hdisc)) hz fit
    simpa only [mul_assoc] using key
  · exact absurd hex hne

/-! ## The degree hypotheses discharged -/

lemma diffY_degree (Cs : Finset (E m n)) : (diffY (p := p) Cs).totalDegree ≤ Cs.card := by
  unfold diffY
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ c ∈ Cs, (1 - X (R := ZMod p) c).totalDegree ≤ ∑ _c ∈ Cs, 1 :=
        Finset.sum_le_sum fun c _ =>
          (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X _).le)
    _ = Cs.card := by simp

/-- `singleton_succ` with the degree hypothesis discharged (`D = k + |C|`): only the decoder
tails remain. -/
theorem singleton_succ_k {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (fit : 2*(k + J.C.card) + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) => l.1 = .success 0 →
      ∀ T ∈ allSupports k l.2.P l.2.B, Graded.ZeroAt S v (2*T.card) (rename x (mon T)))
      (1 : Poly p (E m n)) (root Eset U k [J] query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) 0 l = 0 ∨
      Graded.ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k [J] query sat) :=
  singleton_succ hx Eset U k J query sat hz fit hF
    (AtLeaves.mono _ (fun _ _ h _ => (totalDegree_mul _ _).trans
      (Nat.add_le_add h (diffY_degree _))) _ _ (root_deg k Eset U [J] query sat))

/-- `winner_succ` with the degree hypothesis discharged (`D = k + |C|`), for any family. -/
theorem winner_succ_k {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (j : ℕ) (J : Term m n) (hJ : family[j]? = some J)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (fit : 2*(k + J.C.card) + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) => l.1 = .success j →
      ∀ T ∈ allSupports k l.2.P l.2.B, Graded.ZeroAt S v (2*T.card) (rename x (mon T)))
      (1 : Poly p (E m n)) (root Eset U k family query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) j l = 0 ∨
      Graded.ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k family query sat) :=
  winner_succ hx Eset U k family j J hJ query sat hz fit hF
    (AtLeaves.mono _ (fun _ _ h _ => (totalDegree_mul _ _).trans
      (Nat.add_le_add h (diffY_degree _))) _ _ (root_deg k Eset U family query sat))

/-- `singleton_other` with the degree hypothesis discharged (`D = k`). -/
theorem singleton_other_k {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ a : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset) * (C (enU U J) * rename x (unhit (p := p) J.C))).totalDegree ≤ r₀)
    (fit : 2*k + r₀ ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 = .discarded → ∀ T ∈ allSupports k l.2.P l.2.B,
        Graded.ZeroAt S v (2*T.card) (rename x (mon T))) 1 (root Eset U k [J] query sat)) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      (l.1 = .discarded ∨ l.1 = .exhausted) → Graded.ZeroAt S v a (rename x (mon Eset) *
        (C (enU U J) * rename x (unhit J.C)) * rename x P)) 1 (root Eset U k [J] query sat) :=
  singleton_other hx Eset U k J query sat hz fit hF
    (AtLeaves.mono (Q' := fun (l : Label m n) (P : Poly p (E m n)) =>
      l.1 = .discarded → P.totalDegree ≤ k) _ (fun _ _ h _ => h) _ _
      (root_deg k Eset U [J] query sat))

end TheoremP.Mobius.Leaves
