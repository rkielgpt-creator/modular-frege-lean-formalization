module

public import TheoremP.D9Stage
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Classical Finset
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m n : ℕ}

/-! Actual deterministic support-forcing part of Appendix C. All terms in the
chosen restricted list have a nonempty dense set and no diffuse edges.
The separate random-list counting/cover theorem must establish the hypotheses. -/

def appendixCommitState : List (E m n) → State m n → State m n
  | [], st => st
  | e::es,st =>
    if e ∈ st.P then appendixCommitState es st
    else appendixCommitState es {st with P:=insert e st.P,log:=.commit e::st.log}

theorem appendixCommitS (L : List (E m n)) (st : State m n)
    (K : State m n → CutList m n) :
    commitS L st K = K (appendixCommitState L st) := by
  induction L generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [commitS,appendixCommitState]
    split <;> apply ih

theorem appendixCommitP (L : List (E m n)) (st : State m n) :
    (appendixCommitState L st).P = st.P ∪ L.toFinset := by
  induction L generalizing st with
  | nil => simp [appendixCommitState]
  | cons e es ih =>
    simp only [appendixCommitState]
    split
    · rename_i h
      rw [ih]
      ext x
      simp only [List.toFinset_cons,mem_union,mem_insert]
      aesop
    · rw [ih]
      ext x
      simp [or_comm,or_left_comm,or_assoc]

theorem appendixCommitB (L : List (E m n)) (st : State m n) :
    (appendixCommitState L st).B = st.B := by
  induction L generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [appendixCommitState]
    split <;> apply ih

theorem appendixCandidateExists {S U : Finset (E m n)} {st : State m n}
    (fam : List (Term m n)) (i : ℕ)
    (h : ∃ J ∈ fam, Eligible S U st J) :
    ∃ j J, candidate S U st fam i = some (j,J) := by
  induction fam generalizing i with
  | nil => simpa using h
  | cons J L ih =>
    by_cases hj : Eligible S U st J
    · exact ⟨i,J,by simp [candidate,hj]⟩
    · have ht : ∃ J ∈ L, Eligible S U st J := by
        obtain ⟨J',hJ',he⟩ := h
        rcases List.mem_cons.mp hJ' with rfl|hmem
        · exact (hj he).elim
        · exact ⟨J',hmem,he⟩
      obtain ⟨j,J',he⟩ := ih (i+1) ht
      exact ⟨j,J',by simp [candidate,hj,he]⟩

theorem appendixCandidateSound {S U : Finset (E m n)} {st : State m n}
    (fam : List (Term m n)) (i j : ℕ) (J : Term m n)
    (h : candidate S U st fam i = some (j,J)) :
    J ∈ fam ∧ Eligible S U st J := by
  induction fam generalizing i with
  | nil => simp [candidate] at h
  | cons J' L ih =>
    by_cases hj : Eligible S U st J'
    · simp [candidate,hj] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨by simp,hj⟩
    · have hh := ih (i+1) (by simpa [candidate,hj] using h)
      exact ⟨by simp [hh.1],hh.2⟩

theorem appendixCoverSubset (S : Finset (E m n)) (J : Term m n) :
    covering S J ⊆ S := filter_subset _ _

theorem appendixEligibleDisjoint {S : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : Eligible S ∅ st J) : Disjoint (covering S J) st.P := by
  rw [Finset.disjoint_left]
  intro e he hp
  exact h.2.1 e he ⟨hp,appendixCoverSubset S J he,by simp⟩

theorem appendixEligibleNonempty {S : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : Eligible S ∅ st J) (hH : J.H.Nonempty) : (covering S J).Nonempty := by
  obtain ⟨w,hw⟩ := hH
  obtain ⟨e,he,hat,ha⟩ := h.1 w hw
  exact ⟨e,mem_filter.mpr ⟨he,⟨w,hw,hat,ha⟩⟩⟩

theorem appendixNotDecided {S : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : J.H.Nonempty) : ¬ Decided S ∅ st J := by
  intro hd
  obtain ⟨w,hw⟩ := h
  obtain ⟨e,he,_,_⟩ := hd.2 w hw
  simpa using he

theorem appendixSingleCoverEligible {S : Finset (E m n)} {st : State m n} {J : Term m n}
    {e : E m n} (he : e ∈ S) (hp : e ∉ st.P)
    (hC : J.C = ∅) (hw : ∃ w, J.H={w} ∧ At w e ∧ e ∈ J.A w)
    (hcover : covering S J = {e}) : Eligible S ∅ st J := by
  obtain ⟨w,hH,hat,ha⟩ := hw
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have h : v=w := by simpa [hH] using hv
    subst v
    exact ⟨e,he,hat,ha⟩
  · intro f hf
    have h : f=e := by simpa [hcover] using hf
    subst f
    simp [bitZero,hp]
  · simp [hC]

theorem appendixCommitProcessed (L : List (E m n)) (st : State m n) :
    (appendixCommitState L st).processed = st.processed := by
  induction L generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [appendixCommitState]
    split <;> apply ih

def appendixCut (st : State m n) : State m n :=
  {st with log := .cut st.P st.B::st.log}
def appendixStage (st : State m n) (i : ℕ) : State m n :=
  {st with log := .stage i::st.log}
def appendixProcessed (st : State m n) (J : Term m n) : State m n :=
  {st with stage:=st.stage+1,processed:=J::st.processed}

theorem appendixReachCut (S : Finset (E m n)) (fam : List (Term m n))
    (hterms : ∀ J ∈ fam, J.H.Nonempty ∧ J.C = ∅)
    (hcover : ∀ e ∈ S, ∃ J ∈ fam, (∃ w, J.H={w} ∧ At w e ∧ e ∈ J.A w) ∧
      covering S J = {e})
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (hq : ∀ st J, J∈fam → query st J=[])
    (hsat : ∀ st, (∀ J∈st.processed, J∈fam) → sat st=[])
    (fuel : ℕ) (st : State m n) (hP : st.P ⊆ S) (hB : st.B = ∅)
    (hproc : ∀ J∈st.processed, J∈fam) (hfuel : S.card-st.P.card ≤ fuel) :
    (S,∅) ∈ treeS S ∅ S.card fam query sat fuel st := by
  induction fuel generalizing st with
  | zero =>
    have hp : S.card ≤ st.P.card := by omega
    have he : st.P=S := Finset.eq_of_subset_of_card_le hP hp
    simp [treeS,he,hB]
  | succ fuel ih =>
    by_cases hEq : st.P = S
    · simp [treeS,hsat st hproc,starBlockS,endBlockS,hEq,hB]
    · have hlt : st.P.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hP,hEq⟩)
      have hnot : ¬ S.card ≤ st.P.card := by omega
      let cut0 := appendixCut st
      have hc0 : cut0.P = st.P := rfl
      have hb0 : cut0.B = ∅ := hB
      obtain ⟨e,he,hne⟩ : ∃ e ∈ S, e ∉ st.P := by
        by_contra! h
        exact hEq (Finset.Subset.antisymm hP h)
      obtain ⟨J,hJ,hw,hcw⟩ := hcover e he
      have hel : Eligible S ∅ cut0 J := appendixSingleCoverEligible he (by simpa [hc0] using hne)
        (hterms J hJ).2 hw hcw
      obtain ⟨j,K,hcan⟩ := appendixCandidateExists fam 0 ⟨J,hJ,hel⟩
      obtain ⟨hK,hKelig⟩ := appendixCandidateSound fam 0 j K hcan
      obtain ⟨hKH,hKC⟩ := hterms K hK
      let st1 := appendixCommitState (covering S K).toList (appendixStage cut0 j)
      have hst1P : st1.P = st.P ∪ covering S K := by
        simp [st1,appendixCommitP,appendixStage,hc0,Finset.toList_toFinset]
      have hst1B : st1.B = ∅ := by simp [st1,appendixCommitB,appendixStage,hb0]
      have hs1 : st1.P ⊆ S := by
        rw [hst1P]
        exact union_subset hP (appendixCoverSubset S K)
      have hinc : st.P.card < st1.P.card := by
        rw [hst1P]
        have hdis := appendixEligibleDisjoint hKelig
        have hdis' : Disjoint st.P (covering S K) := hdis.symm
        rw [Finset.card_union_of_disjoint hdis']
        have := Finset.card_pos.mpr (appendixEligibleNonempty hKelig hKH)
        omega
      -- Expansion keeps the commitment cut, the two empty stages and the recursive path.
      simp only [treeS,hsat st hproc,starBlockS,endBlockS,if_neg hnot]
      change (S,∅) ∈ (st.P,st.B)::(match candidate S ∅ cut0 fam 0 with
        | none => [(cut0.P,cut0.B)]
        | some (i,J) => commitS (covering S J).toList (appendixStage cut0 i) _)
      rw [hcan]
      dsimp only
      rw [appendixCommitS]
      change (S,∅) ∈ (st.P,st.B)::((st1.P,st1.B):: _)
      by_cases hcap : S.card ≤ st1.P.card
      · have heq : st1.P = S := Finset.eq_of_subset_of_card_le hs1 hcap
        simp [heq,hst1B]
      · have hnd : ¬ Decided S ∅ (appendixCut (appendixCut (appendixCut st1))) K :=
          appendixNotDecided hKH
        have hproc' : ∀ J∈(appendixProcessed (appendixCut (appendixCut (appendixCut st1))) K).processed, J∈fam := by
          intro J hJ
          have hh : st1.processed = st.processed := by
            simp [st1,appendixCommitProcessed,appendixStage,cut0,appendixCut]
          change J∈K::st1.processed at hJ
          rcases List.mem_cons.mp hJ with rfl|hJ
          · exact hK
          · exact hproc _ (hh ▸ hJ)
        have hcap' : ¬ S.card ≤ (appendixCommitState (covering S K).toList (appendixStage cut0 j)).P.card := hcap
        have hq' := hq (appendixCut st1) K hK
        dsimp [st1,appendixCut] at hq' hnd
        simp only [List.mem_cons,if_neg hcap',hq',starBlockS,endBlockS,hKC,Finset.toList_empty,testBlockS,
          appendixCut,hnd]
        have hrec := ih (appendixProcessed (appendixCut (appendixCut (appendixCut st1))) K)
          hs1 hst1B hproc' (by change S.card-st1.P.card ≤ fuel; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr hrec)))

/-- For every seed with a distinct type-one allowed edge in the family, the
actual empty-diffuse stage tree has that seed in its discarded support family. -/
theorem appendixDeterministicSupport (S : Finset (E m n)) (fam : List (Term m n))
    (hm : IsMatching S)
    (hterms : ∀ J ∈ fam, J.H.Nonempty ∧ J.C = ∅)
    (hcover : ∀ e ∈ S, ∃ J ∈ fam, (∃ w, J.H={w} ∧ At w e ∧ e ∈ J.A w) ∧
      covering S J = {e})
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (hq : ∀ st J, J∈fam → query st J=[])
    (hsat : ∀ st, (∀ J∈st.processed, J∈fam) → sat st=[]) :
    S ∈ globalFamily S ∅ S.card fam query sat := by
  have h := appendixReachCut S fam hterms hcover query sat hq hsat (S.card+1) ⟨∅,∅,0,[],[]⟩
    (by simp) rfl (by simp) (by simp)
  have hs : S ∈ allSupports S.card S ∅ := by
    simp [allSupports,hm]
  unfold globalFamily
  have hf : ∀ (L : CutList m n) (q : Finset (E m n) × Finset (E m n)), q∈L →
      ∀ T∈allSupports S.card q.1 q.2,
        T∈(L.map (fun q=> allSupports S.card q.1 q.2)).foldr (·∪·) ∅ := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro q hq T hT
      rcases List.mem_cons.mp hq with rfl|hL
      · exact mem_union_left _ hT
      · exact mem_union_right _ (ih q hL T hT)
  exact hf _ (S,∅) h S hs

#print axioms appendixDeterministicSupport
end TheoremP.Mobius.Stage

