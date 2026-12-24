module

public import TheoremP.D9Peel

@[expose] public section
/-! HELD H10. Every actual edge event is fresh at snapshots. The induction
adapts D9StarCut.treeSt_ind to track freshness of the nonstar answers too. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred
variable {M N m n : ℕ}

def actualEdge : Step m n → Option (E m n)
  | .commit e | .star _ e | .sat _ e | .force e | .present e => some e
  | _ => none

def actualOK (st : State m n) : Prop :=
  (st.log.filterMap actualEdge).toFinset = st.P ∧ (st.log.filterMap actualEdge).Nodup

namespace Actual

lemma add (st : State m n) (s : Step m n) (e : E m n)
    (h : actualOK st) (hs : actualEdge s = some e) (he : e ∉ st.P) :
    actualOK { st with P := insert e st.P, log := s :: st.log } := by
  simp only [actualOK, List.filterMap_cons, hs, List.toFinset_cons, h.1, List.nodup_cons]
  exact ⟨trivial,fun hmem => he (h.1 ▸ List.mem_toFinset.mpr hmem), h.2⟩

lemma skip (st : State m n) (s : Step m n) (B : Finset (E m n))
    (h : actualOK st) (hs : actualEdge s = none) :
    actualOK { st with B := B, log := s :: st.log } := by
  simpa only [actualOK, List.filterMap_cons, hs] using h

def QGood (K : State m n → StList m n) : Prop := ∀ st, actualOK st → ∀ s ∈ K st, actualOK s

lemma commitSt_Q {K : State m n → StList m n} (hK : QGood K) :
    ∀ (es : List (E m n)) (st : State m n), actualOK st → ∀ s ∈ commitSt es st K, actualOK s
  | [], st, h => hK st h
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs with he
    · exact commitSt_Q hK es st h
    · exact commitSt_Q hK es _ (add st (.commit e) e h rfl he)

variable (Eset U : Finset (E m n)) (k : ℕ)

lemma starBlockSt_Q (isSat : Bool) {K : State m n → StList m n} (hK : QGood K) :
    ∀ (ws : List (Vtx m n)) (st : State m n), actualOK st →
      ∀ s ∈ starBlockSt Eset isSat ws st K, actualOK s
  | [], st, h => hK st h
  | w :: ws, st, h => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro s hs
      obtain ⟨e, -, hs⟩ := List.mem_flatMap.mp hs
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · have hans' := add st (if isSat then Step.sat w e else Step.star w e) e h
          (by cases isSat <;> rfl) (fun he => hw e he h1.1)
        by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hs
          exact hs ▸ hans'
        · simp only [ite_eq_left h1, ite_eq_right h2] at hs
          exact starBlockSt_Q isSat hK ws _ hans' s hs
      · simp [ite_eq_right h1] at hs
    · simp only [starBlockSt, ite_eq_right hw]
      exact starBlockSt_Q isSat hK ws st h

lemma testBlockSt_Q {K : State m n → StList m n} (hK : QGood K) :
    ∀ (es : List (E m n)) (st : State m n), actualOK st → ∀ s ∈ testBlockSt Eset k es st K, actualOK s
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State m n, actualOK st' → ∀ s ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), actualOK s := by
      intro st' h' s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h'
      · split_ifs at hs
        · simp at hs
        · exact testBlockSt_Q hK es _ (skip st' (.cut st'.P st'.B) st'.B h' rfl) s hs
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact testBlockSt_Q hK es st h
    rw [ite_eq_right c1]
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]
      exact hnext _ (add st (.force e) e h rfl (fun he => c1 (Or.inl he)))
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]; exact hnext _ (skip st (.absent e) (insert e st.B) h rfl)
    rw [ite_eq_right c3]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hnext _ (skip st (.absent e) (insert e st.B) h rfl) s hs
    · exact hnext _ (add st (.present e) e h rfl (fun he => c1 (Or.inl he))) s hs

lemma endBlockSt_Q {K : State m n → StList m n} (hK : QGood K) :
    QGood (endBlockSt k K) := by
  intro st h s hs
  simp only [endBlockSt] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h
  · split_ifs at hs
    · simp at hs
    · exact hK _ (skip st (.cut st.P st.B) st.B h rfl) s hs

theorem treeSt_ind (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n), actualOK st →
      ∀ s ∈ treeSt Eset U k family query sat fuel st, actualOK s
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
        (skip st (.stage i) st.B h rfl) s hs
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

end Actual

lemma actual_unique (l : List (Step m n)) (h : (l.filterMap actualEdge).Nodup)
    {s t : Step m n} (hs : s ∈ l) (ht : t ∈ l) {e : E m n}
    (he : actualEdge s = some e) (hf : actualEdge t = some e) : s = t := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    have hnd : (l.filterMap actualEdge).Nodup := by
      rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · simp only [List.filterMap_cons, he, List.nodup_cons] at h
      exact False.elim (h.1 (List.mem_filterMap.mpr ⟨_,ht,hf⟩))
    · simp only [List.filterMap_cons, hf, List.nodup_cons] at h
      exact False.elim (h.1 (List.mem_filterMap.mpr ⟨_,by assumption,he⟩))
    · exact ih hnd hs ht

lemma mem_logStars_iff (e : E m n) (l : List (Step m n)) :
    e ∈ logStars l ↔ ∃ w, Step.star w e ∈ l := by
  induction l with
  | nil => simp [logStars]
  | cons s l ih => cases s <;> simp only [logStars, List.mem_cons, ih, exists_or, Step.star.injEq, exists_eq_left] <;> simp

lemma cmts_eq_logCommits (l : List (Step m n)) :
    cmts l = (logCommits l).toFinset := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [cmts,logCommits,ih]

lemma fictSet_eq_zip (cs l : List (Vtx m n)) :
    fictSet cs l 0 = ((cs.zip l).filterMap fun p => pairEdge p.1 p.2).toFinset := by
  ext e
  simp only [fictSet,mem_filter,mem_univ,true_and,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨i,h1,h2,_,he⟩
    have h : i < (cs.zip l).length := by simp [h1,h2]
    exact ⟨_,List.getElem_mem h, by simpa only [List.getElem_zip] using he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip] at he
    simp only [List.length_zip,lt_min_iff] at hi
    exact ⟨i,hi.2,hi.1,Nat.zero_le i,he⟩

theorem enc_commit_tree {W : Type}
    (centers : Restriction M N m n → Finset (E m n) → List (Vtx m n))
    (word : Input (Restriction M N m n) m n (Vtx m n) → W)
    (S : TreeSide (Restriction M N m n) m n (Vtx m n))
    (y : Input (Restriction M N m n) m n (Vtx m n))
    (Eset U : Finset (E m n)) (fam : List (Term m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩)
    (hT : y.1.2 ∈ allSupports k x.P x.B)
    (ho : (S.order y.1.1 y.1.2).toFinset = y.1.2)
    (hc : centers y.1.1 y.1.2 = centersAux x.log.reverse)
    (bit bit' : E m n → Bool)
    (htag : S.tag y.1.1 y.1.2 = tagOf x.log bit (tagRestOf x.log bit')) :
    (enc (EncData.ofRestriction centers word) S y).1 =
      y.1.1.extend (cmts x.log ∪ fictSet (centersAux x.log.reverse) y.2 0) := by
  have hf := Actual.treeSt_ind Eset U k fam query sat fuel _ (by simp [actualOK]) x hx
  have hi := root_inv Eset U fam k query sat fuel hx
  have heq : (newCommits S y).toFinset = cmts x.log := by
    ext e
    simp only [newCommits,List.mem_toFinset,List.mem_filter,htag,tagOf,tagRestOf,decide_eq_true_eq]
    constructor
    · rintro ⟨_,h⟩
      rw [cmts_eq_logCommits,List.mem_toFinset]
      split_ifs at h <;> first | assumption | simp at h
    · intro he
      have het := (mem_allSupports_iff hT).2.2 (hi.1.1.symm ▸ cmts_sub_logP x.log he)
      refine ⟨List.mem_toFinset.mp (ho.symm ▸ het),?_⟩
      have hn : e ∉ logStars x.log.reverse := by
        intro h
        obtain ⟨w,hw⟩ := (mem_logStars_iff _ _).mp h
        obtain ⟨u,v,hu⟩ := mem_cmts he
        have hcom : Step.commit e ∈ x.log := by rw [hu]; simp
        have bad := actual_unique _ hf.2 hcom (List.mem_reverse.mp hw) (e := e) rfl rfl
        cases bad
      rw [cmts_eq_logCommits,List.mem_toFinset] at he
      simp [hn,he]
  have hfi : (fictEdges (EncData.ofRestriction centers word) y).toFinset =
      fictSet (centersAux x.log.reverse) y.2 0 := by
    simp only [fictEdges, EncData.ofRestriction,hc,fictSet_eq_zip]
  change y.1.1.fixed ∪ ((newCommits S y).map y.1.1.edge).toFinset ∪
    ((fictEdges (EncData.ofRestriction centers word) y).map y.1.1.edge).toFinset = _
  rw [Restriction.extend,← heq,← hfi, map_union,union_assoc]
  ext f
  simp only [List.mem_toFinset,mem_union,List.mem_map,mem_map]

#print axioms Actual.treeSt_ind
#print axioms enc_commit_tree
end TheoremP.Mobius.Stage

