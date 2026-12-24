module

public import TheoremP.D9CommitBridge
public import TheoremP.D9CommitTag

@[expose] public section

/-!
# Unique residual events on a witness log

The list of *all tests* is duplicate-free. This must be shown separately
from uniqueness of positive answers. A negative test can be followed by a
discarded star or saturation answer to the same edge. For the residual
stream we keep only support edges of role 3. Each has one test, including
every Q edge, and every retained test has one such support edge.

The tree induction follows Actual.treeSt_ind of D9CommitBridge (PR 990).
Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
variable {m n : ℕ}

namespace Tested
def trial : Step m n → Option (E m n)
  | .force e | .present e | .absent e => some e
  | _ => none

def Good (st : State m n) : Prop :=
  let xs := st.log.filterMap trial
  xs.Nodup ∧ st.B ⊆ xs.toFinset ∧ xs.toFinset ⊆ st.P ∪ st.B

lemma skip (st : State m n) (s : Step m n) (B : Finset (E m n))
    (h : Good st) (hs : trial s = none) (hb : B = st.B) :
    Good { st with B := B, log := s :: st.log } := by
  simpa only [Good, List.filterMap_cons, hs, hb] using h

lemma other (st : State m n) (s : Step m n) (e : E m n)
    (h : Good st) (hs : trial s = none) :
    Good { st with P := insert e st.P, log := s :: st.log } := by
  simp only [Good, List.filterMap_cons, hs]
  exact ⟨h.1,h.2.1,h.2.2.trans (union_subset_union (subset_insert _ _) (Subset.refl _))⟩

lemma positive (st : State m n) (s : Step m n) (e : E m n)
    (h : Good st) (hs : trial s = some e) (he : ¬ (e ∈ st.P ∨ e ∈ st.B)) :
    Good { st with P := insert e st.P, log := s :: st.log } := by
  simp only [Good, List.filterMap_cons, hs, List.nodup_cons, List.toFinset_cons]
  exact ⟨⟨fun hm => he (mem_union.mp (h.2.2 (List.mem_toFinset.mpr hm))), h.1⟩,
    h.2.1.trans (subset_insert _ _), insert_subset (mem_union_left _ (mem_insert_self _ _))
      (h.2.2.trans (union_subset_union (subset_insert _ _) (Subset.refl _)))⟩

lemma negative (st : State m n) (e : E m n)
    (h : Good st) (he : ¬ (e ∈ st.P ∨ e ∈ st.B)) :
    Good { st with B := insert e st.B, log := .absent e :: st.log } := by
  simp only [Good, List.filterMap_cons, trial, List.nodup_cons, List.toFinset_cons]
  exact ⟨⟨fun hm => he (mem_union.mp (h.2.2 (List.mem_toFinset.mpr hm))), h.1⟩,
    insert_subset (mem_insert_self _ _) (h.2.1.trans (subset_insert _ _)),
    insert_subset (mem_union_right _ (mem_insert_self _ _))
      (h.2.2.trans (union_subset_union (Subset.refl _) (subset_insert _ _)))⟩

def QGood (K : State m n → StList m n) : Prop := ∀ st, Good st → ∀ s ∈ K st, Good s

lemma commitSt_Q {K : State m n → StList m n} (hK : QGood K) :
    ∀ (es : List (E m n)) (st : State m n), Good st → ∀ s ∈ commitSt es st K, Good s
  | [], st, h => hK st h
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs with he
    · exact commitSt_Q hK es st h
    · exact commitSt_Q hK es _ (other st (.commit e) e h rfl)

variable (Eset U : Finset (E m n)) (k : ℕ)

lemma starBlockSt_Q (isSat : Bool) {K : State m n → StList m n} (hK : QGood K) :
    ∀ (ws : List (Vtx m n)) (st : State m n), Good st →
      ∀ s ∈ starBlockSt Eset isSat ws st K, Good s
  | [], st, h => hK st h
  | w :: ws, st, h => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro s hs
      obtain ⟨e, -, hs⟩ := List.mem_flatMap.mp hs
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · have hans' := other st (if isSat then Step.sat w e else Step.star w e) e h
          (by cases isSat <;> rfl)
        by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hs
          exact hs ▸ hans'
        · simp only [ite_eq_left h1, ite_eq_right h2] at hs
          exact starBlockSt_Q isSat hK ws _ hans' s hs
      · simp [ite_eq_right h1] at hs
    · simp only [starBlockSt, ite_eq_right hw]
      exact starBlockSt_Q isSat hK ws st h

lemma testBlockSt_Q {K : State m n → StList m n} (hK : QGood K) :
    ∀ (es : List (E m n)) (st : State m n), Good st → ∀ s ∈ testBlockSt Eset k es st K, Good s
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State m n, Good st' → ∀ s ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), Good s := by
      intro st' h' s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h'
      · split_ifs at hs
        · simp at hs
        · exact testBlockSt_Q hK es _ (skip st' (.cut st'.P st'.B) st'.B h' rfl rfl) s hs
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact testBlockSt_Q hK es st h
    rw [ite_eq_right c1]
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]
      exact hnext _ (positive st (.force e) e h rfl c1)
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]; exact hnext _ (negative st e h c1)
    rw [ite_eq_right c3]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hnext _ (negative st e h c1) s hs
    · exact hnext _ (positive st (.present e) e h rfl c1) s hs

lemma endBlockSt_Q {K : State m n → StList m n} (hK : QGood K) :
    QGood (endBlockSt k K) := by
  intro st h s hs
  simp only [endBlockSt] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h
  · split_ifs at hs
    · simp at hs
    · exact hK _ (skip st (.cut st.P st.B) st.B h rfl rfl) s hs

theorem treeSt_ind (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n), Good st →
      ∀ s ∈ treeSt Eset U k family query sat fuel st, Good s
  | 0, st, h => by intro s hs; simp [treeSt] at hs; exact hs ▸ h
  | fuel+1, st0, h0 => by
    simp only [treeSt]
    refine starBlockSt_Q Eset true (endBlockSt_Q k ?_) _ _ h0
    intro st h s hs
    dsimp only at hs
    revert hs
    cases hc : candidate Eset U st family 0 with
    | none => intro hs; simp at hs; exact hs ▸ h
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hs
      dsimp only at hs
      refine commitSt_Q (endBlockSt_Q k ?_) _ _
        (skip st (.stage i) st.B h rfl rfl) s hs
      intro st1 h1 s1 hs1
      refine starBlockSt_Q Eset false (endBlockSt_Q k ?_) _ _ h1 s1 hs1
      intro st2 h2 s2 hs2
      refine testBlockSt_Q Eset k (endBlockSt_Q k ?_) _ _ h2 s2 hs2
      intro st3 h3 s3 hs3
      dsimp only at hs3
      split_ifs at hs3
      · simp at hs3; exact hs3 ▸ h3
      · exact treeSt_ind family query sat fuel
          { st3 with stage := st3.stage + 1, processed := J :: st3.processed }
          h3 s3 hs3

lemma mem_commits (e : E m n) (l : List (Step m n)) :
    e ∈ logCommits l ↔ Step.commit e ∈ l := by
  induction l with
  | nil => simp [logCommits]
  | cons s l ih => cases s <;> simp [logCommits, ih]

lemma mem_sats (e : E m n) (l : List (Step m n)) :
    e ∈ logSats l ↔ ∃ w, Step.sat w e ∈ l := by
  induction l with
  | nil => simp [logSats]
  | cons s l ih =>
    cases s <;> simp only [logSats, List.mem_cons, ih, exists_or, Step.sat.injEq, exists_eq_left] <;> simp

def residuals (bit seed : E m n → Bool) (l : List (Step m n)) (T : Finset (E m n)) :=
  T.filter fun e => (tagOf l bit (tagRestOf l seed) e).1 = 3

lemma touched {st : State m n} (bit seed : E m n → Bool)
    (ha : actualOK st) (hs : Good st)
    {T : Finset (E m n)} (ht : T ∈ allSupports k st.P st.B) :
    residuals bit seed st.log T ⊆ (st.log.filterMap trial).toFinset := by
  intro e he
  obtain ⟨he,hr⟩ := mem_filter.mp he
  by_cases hp : e ∈ st.P
  · rw [← ha.1, List.mem_toFinset, List.mem_filterMap] at hp
    obtain ⟨s, hs', heq⟩ := hp
    apply List.mem_toFinset.mpr
    apply List.mem_filterMap.mpr
    refine ⟨s, hs', ?_⟩
    have hh : e ∉ logStars st.log.reverse ∧ e ∉ logCommits st.log ∧ e ∉ logSats st.log := by
      unfold tagOf tagRestOf at hr
      split_ifs at hr with h₀ h₁ h₂
      · simp at hr
      · simp at hr
      · simp at hr
      · exact ⟨h₀,h₁,h₂⟩
    rw [mem_logStars_iff, mem_commits, mem_sats] at hh
    cases s <;> simp only [actualEdge, Option.some.injEq, reduceCtorEq] at heq
    all_goals subst e
    all_goals first | rfl | exact False.elim (hh.2.1 hs') |
      exact False.elim (hh.2.2 ⟨_, hs'⟩) | exact False.elim (hh.1 ⟨_, List.mem_reverse.mpr hs'⟩)
  · obtain ⟨B',hb,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact hs.2.1 (mem_filter.mp (mem_powerset.mp hb ((mem_union.mp he).resolve_left hp))).1

theorem unique_stream (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k family query sat fuel ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E m n)} (ht : T ∈ allSupports k x.P x.B)
    (bit seed : E m n → Bool) :
    let R := residuals bit seed x.log T
    let order := (x.log.filterMap trial).reverse.filter fun e => decide (e ∈ R)
    order.Nodup ∧ order.toFinset = R := by
  intro R order
  have hg := treeSt_ind Eset U k family query sat fuel _ (by simp [Good]) x hx
  have ha := Actual.treeSt_ind Eset U k family query sat fuel _ (by simp [actualOK]) x hx
  have htch : R ⊆ (x.log.filterMap trial).toFinset := touched k bit seed ha hg ht
  refine ⟨List.Nodup.filter _ (List.nodup_reverse.mpr hg.1), ?_⟩
  ext e
  simp only [order, List.mem_toFinset, List.mem_filter, List.mem_reverse, decide_eq_true_eq]
  exact ⟨And.right, fun he => ⟨List.mem_toFinset.mp (htch he),he⟩⟩

end Tested
end TheoremP.Mobius.Stage
