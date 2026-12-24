module

public import TheoremP.D9DecodeStage
public import TheoremP.D9Extras
public import TheoremP.D9ExtendDet

@[expose] public section
/-! HELD H10. Recover the remaining matching for a stage from the original
augmented matching, previously decoded commitments and earlier centers. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred
variable {M N m n : ℕ}

def peel (R C : Finset (E M N)) (A : List (Vtx M N)) : Finset (E M N) :=
  (R \ C).filter fun e => ∀ w ∈ A, ¬ At w e

lemma peel_extend (r : Restriction M N m n) (R C : Finset (E m n)) (A : List (Vtx m n)) :
    peel (r.extend R) (C.map r.edge) (A.map r.vertex) = r.extend (peel R C A) := by
  unfold peel
  rw [← r.extend_sdiff]
  ext f
  simp only [Restriction.extend, mem_filter, mem_union, mem_map, List.mem_map]
  constructor
  · rintro ⟨hf | ⟨e,h,rfl⟩,hw⟩
    · exact Or.inl hf
    · exact Or.inr ⟨e, ⟨h,fun w h' he => hw _ ⟨w,h',rfl⟩ ((r.incident e w).mpr he)⟩,rfl⟩
  · rintro (hf | ⟨e,⟨he,hw⟩,rfl⟩)
    · refine ⟨Or.inl hf,?_⟩
      rintro _ ⟨w,_,rfl⟩
      exact r.free w f hf
    · refine ⟨Or.inr ⟨e,he,rfl⟩,?_⟩
      rintro _ ⟨w,h,rfl⟩ hat
      exact hw w h ((r.incident e w).mp hat)

lemma cmts_concat (a b : List (Step m n)) : cmts (a ++ b) = cmts a ∪ cmts b := by
  induction a with
  | nil => simp [cmts]
  | cons x a ih => cases x <;> simp [cmts, ih]

lemma older_center {s : State m n} {Eset U : Finset (E m n)} {fam : List (Term m n)}
    (h : InvC Eset U fam s) {a b : List (Step m n)} (hs : s.log = a ++ b)
    {w : Vtx m n} (hw : w ∈ centersAux b.reverse) : ∃ e ∈ logP b, At w e := by
  have key : ∀ l : List (Step m n), w ∈ centersAux l → ∃ f, Step.star w f ∈ l := by
    intro l
    induction l with
    | nil => simp [centersAux]
    | cons y l ih =>
      intro hy
      cases y with
      | star v f =>
        simp only [centersAux, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨f, List.mem_cons_self⟩
        · obtain ⟨f', hf'⟩ := ih hy; exact ⟨f', List.mem_cons_of_mem _ hf'⟩
      | _ => obtain ⟨f', hf'⟩ := ih (by simpa [centersAux] using hy); exact ⟨f', List.mem_cons_of_mem _ hf'⟩
  obtain ⟨e,he⟩ := key _ hw
  rw [List.mem_reverse] at he
  obtain ⟨a',b',hb⟩ := List.append_of_mem he
  refine ⟨e,?_,h.1.2.2.2.2.2.2.2 (a ++ a') w e b' (by rw [hs,hb,List.append_assoc])⟩
  rw [hb,logP_append]
  exact mem_union_right _ (by simp [logP])

lemma peel_fict {cs A l : List (Vtx m n)} (ha : A <+: cs)
    (hnd : cs.Nodup) {T : Finset (E m n)} (hA : ∀ w ∈ A, w ∈ ends T)
    (hl : ∀ b ∈ l, b ∉ ends T) (C : Finset (E m n)) (hc : C ⊆ T) :
    peel (fictSet cs l 0) C A = fictSet cs l A.length := by
  ext e
  simp only [peel, fictSet, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨i,h1,h2,_,he⟩,_⟩,hf⟩
    refine ⟨i,h1,h2,?_,he⟩
    by_contra! hi
    exact hf cs[i] (by rw [← ha.getElem hi]; exact List.getElem_mem hi) (pairEdge_at he)
  · rintro ⟨i,h1,h2,hi,he⟩
    have hu := hl _ (List.getElem_mem h1)
    refine ⟨⟨⟨i,h1,h2,Nat.zero_le _,he⟩,?_⟩,?_⟩
    · intro h
      apply hu
      have hm := hc h
      generalize hl' : l[i] = z at he ⊢
      generalize hc' : cs[i] = w at he
      cases w <;> cases z <;> simp [pairEdge] at he <;> subst e <;> simp [ends] <;> exact ⟨_,hm⟩
    · intro w hw hat
      have hn : w ≠ cs[i] := by
        obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hw
        have hjc : j < cs.length := hj.trans_le ha.length_le
        intro eq
        have heq : cs[j] = cs[i] := (ha.getElem hj).symm.trans (hj'.trans eq)
        have := hnd.getElem_inj_iff.mp heq
        omega
      have hw' : w ≠ l[i] := fun heq => hu (heq ▸ hA w hw)
      have hend := pairEdge_ends he
      cases w <;> simp only [At] at hat <;> subst_vars <;> grind

lemma peel_union (R S C : Finset (E m n)) (A : List (Vtx m n)) :
    peel (R ∪ S) C A = peel R C A ∪ peel S C A := by
  ext e
  simp only [peel, mem_filter, mem_sdiff, mem_union]
  tauto

/-- Recover R at any split. The decoder sees the original augmented matching,
the full images of earlier commitments and earlier centers. -/
theorem peel_tree (r : Restriction M N m n)
    (Eset U : Finset (E m n)) (fam : List (Term m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat (k+1) ⟨∅, ∅, 0, [], []⟩)
    {T : Finset (E m n)} (hT : T ∈ allSupports k x.P x.B) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ fam x.log (ends T)).slots.length (s₀ fam x.log (ends T)))
    {a b : List (Step m n)} (hs : x.log = a ++ b) :
    peel (r.extend (cmts x.log ∪ fictSet (centersAux x.log.reverse) l 0))
      ((cmts b).map r.edge) ((centersAux b.reverse).map r.vertex) =
        r.extend (cmts a ∪ fictSet (centersAux x.log.reverse) l (centersAux b.reverse).length) := by
  have hi := root_inv Eset U fam k query sat _ hx
  have hp : logP b ⊆ x.P := by rw [hi.1.1,hs,logP_append]; exact subset_union_right
  have ht := (mem_allSupports_iff hT).2.2
  have ha : centersAux b.reverse <+: centersAux x.log.reverse := by
    rw [hs,List.reverse_append,centersAux_append]
    exact ⟨_,rfl⟩
  have hA : ∀ w ∈ centersAux b.reverse, w ∈ ends T := by
    intro w hw
    obtain ⟨e,he,hat⟩ := older_center hi hs hw
    cases w with
    | inl i => exact mem_union_left _ (mem_image.mpr ⟨e,ht (hp he),congrArg Sum.inl hat⟩)
    | inr j => exact mem_union_right _ (mem_image.mpr ⟨e,ht (hp he),congrArg Sum.inr hat⟩)
  have hn : (centersAux x.log.reverse).Nodup := by
    rw [centersAux_reverse,List.nodup_reverse,centersAux_eq]
    exact (cut_CCut Eset U k fam query sat hx).1
  have hf : ∀ z ∈ l, z ∉ ends T := (cstate_fresh _ _ l hl).2.1
  have hc : peel (cmts x.log) (cmts b) (centersAux b.reverse) = cmts a := by
    rw [hs,cmts_concat]
    ext e
    simp only [peel,mem_filter,mem_sdiff,mem_union]
    constructor
    · exact fun h => h.1.1.resolve_right h.1.2
    · intro he
      have hnew : e ∉ logP b := by
        obtain ⟨u,v,hu⟩ := mem_cmts he
        have hh := (hi.1.2.2.1 u e (v ++ b) (by rw [hs,hu]; simp)).1
        rw [logP_append] at hh
        exact fun h => hh (mem_union_right _ h)
      refine ⟨⟨Or.inl he,fun hm => hnew (cmts_sub_logP _ hm)⟩,?_⟩
      intro w hw hat
      obtain ⟨f,hf',hat'⟩ := older_center hi hs hw
      have het : e ∈ T := ht (by rw [hi.1.1,hs,logP_append]; exact mem_union_left _ (cmts_sub_logP _ he))
      have eq := at_unique' (mem_allSupports_iff hT).1 het (ht (hp hf')) hat hat'
      exact hnew (eq.symm ▸ hf')
  rw [peel_extend,peel_union,hc,peel_fict ha hn hA hf _ ((cmts_sub_logP b).trans (hp.trans ht))]

#print axioms peel_tree
end TheoremP.Mobius.Stage

