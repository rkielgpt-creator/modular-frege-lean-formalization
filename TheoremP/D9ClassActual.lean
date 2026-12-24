module

public import TheoremP.D9ClassPartner
public import TheoremP.D9FreshWit
public import TheoremP.D9RestrictLayer

@[expose] public section

/-!
# Actual class partners in the augmented matching

A star answer's opposite endpoint belongs to the support. It is absent
from the fictitious labels and cannot be a different center, since the
assignment of star answers to centers is a matching with no duplicate
edge. The encoder writes only non-star commitments. Thus this endpoint
is free even in the augmented matching.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {m n b : ℕ}

private lemma pair_snd_inj {α β : Type} {ps : List (α × β)}
    (h : (ps.map Prod.snd).Nodup) {p q : α × β} (hp : p ∈ ps) (hq : q ∈ ps)
    (he : p.2 = q.2) : p = q := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hp with hpl | hpr
    · rcases List.mem_cons.mp hq with hql | hqr
      · exact hpl.trans hql.symm
      · exact (h.1 (List.mem_map.mpr ⟨q,hqr,he.symm.trans (congrArg Prod.snd hpl)⟩)).elim
    · rcases List.mem_cons.mp hq with hql | hqr
      · exact (h.1 (List.mem_map.mpr ⟨p,hpr,he.trans (congrArg Prod.snd hql)⟩)).elim
      · exact ih h.2 hpr hqr

private lemma mate_not_center {T : Finset (E m n)} (hT : IsMatching T)
    {l : List (Step m n)} (ht : TreeStars l T) (ha : ∀ p ∈ starPairs l, At p.1 p.2)
    {p : Vtx m n × E m n} (hp : p ∈ starPairs l) :
    mate p.1 p.2 ∉ centersAux l.reverse := by
  rw [centersAux_reverse,List.mem_reverse,centersAux_eq]
  intro h
  obtain ⟨q,hq,he⟩ := List.mem_map.mp h
  have hn := ht.1
  rw [logStars_reverse,List.nodup_reverse,logStars_eq] at hn
  have hm : ∀ r ∈ starPairs l, r.2 ∈ T := by
    intro r hr
    apply ht.2
    rw [logStars_reverse,List.mem_reverse,logStars_eq]
    exact List.mem_map_of_mem hr
  have hq' := ha q hq
  rw [he] at hq'
  have h := pair_snd_inj hn hp hq
    (at_unique' hT (hm p hp) (hm q hq) (mate_at _ _) hq')
  subst q
  rcases p with ⟨w,e⟩
  cases w <;> cases he

private lemma free_mate_fict {T : Finset (E m n)} (hT : IsMatching T)
    {l : List (Step m n)} (ht : TreeStars l T) (ha : ∀ p ∈ starPairs l, At p.1 p.2)
    {xs : List (Vtx m n)} (hx : ∀ w ∈ xs, w ∉ ends T)
    {p : Vtx m n × E m n} (hp : p ∈ starPairs l) {f : E m n}
    (hf : f ∈ ((centersAux l.reverse).zip xs).filterMap (fun a => pairEdge a.1 a.2)) :
    ¬ At (mate p.1 p.2) f := by
  intro hw
  have he : p.2 ∈ T := ht.2 _ (by
    rw [logStars_reverse,List.mem_reverse,logStars_eq]
    exact List.mem_map_of_mem hp)
  have hg := fict_ends _ _ f hf
  have hm : mate p.1 p.2 ∈ centersAux l.reverse ++ xs := by
    rcases p with ⟨w,e⟩
    cases w with
    | inl x =>
      change (Sum.inr e.2 : Vtx m n) ∈ centersAux l.reverse ++ xs
      rw [← (show f.2 = e.2 from hw)]
      exact hg.2
    | inr x =>
      change (Sum.inl e.1 : Vtx m n) ∈ centersAux l.reverse ++ xs
      rw [← (show f.1 = e.1 from hw)]
      exact hg.1
  have hxs := (List.mem_append.mp hm).resolve_left (mate_not_center hT ht ha hp)
  apply hx _ hxs
  rcases p with ⟨w,e⟩
  cases w with
  | inl _ => exact (ends_mem he).2
  | inr _ => exact (ends_mem he).1

private lemma mate_vertex (ρ : Restriction (m+b) m (n+b) n)
    (w : Vtx (n+b) n) (e : E (n+b) n) :
    mate (ρ.vertex w) (ρ.edge e) = ρ.vertex (mate w e) := by cases w <;> rfl

theorem readable_of_log (ρ : Restriction (m+b) m (n+b) n)
    {T : Finset (E (n+b) n)} (hT : IsMatching T)
    {l : List (Step (n+b) n)} (ht : TreeStars l T) (ha : ∀ p ∈ starPairs l, At p.1 p.2)
    {xs : List (Vtx (n+b) n)} (hx : ∀ w ∈ xs, w ∉ ends T)
    (commits : List (E (n+b) n)) (hc : ∀ e ∈ commits, e ∈ T ∧ e ∉ logStars l.reverse) :
    let fic := ((centersAux l.reverse).zip xs).filterMap (fun a => pairEdge a.1 a.2)
    let R := ρ.fixed ∪ (commits.map ρ.edge).toFinset ∪ (fic.map ρ.edge).toFinset
    ReadableCenters R (T.map ρ.edge) ((centersAux l.reverse).map ρ.vertex).toFinset := by
  intro fic R w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  rw [centersAux_reverse,List.mem_reverse,centersAux_eq] at hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  have hstar : p.2 ∈ logStars l.reverse := by
    rw [logStars_reverse,List.mem_reverse,logStars_eq]
    exact List.mem_map_of_mem hp
  have he := ht.2 _ hstar
  refine ⟨ρ.edge p.2,mem_map.mpr ⟨p.2,he,rfl⟩,(ρ.incident _ _).mpr (ha _ hp),?_⟩
  rw [mate_vertex]
  intro f hf hfo
  rcases mem_union.mp hf with hg | hg
  · rcases mem_union.mp hg with hf | hf
    · exact ρ.free _ f hf hfo
    · obtain ⟨g,hgc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
      have hey := at_unique' hT (hc g hgc).1 he ((ρ.incident _ _).mp hfo) (mate_at _ _)
      exact (hc g hgc).2 (hey.symm ▸ hstar)
  · obtain ⟨g,hgf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact free_mate_fict hT ht ha hx hp hgf ((ρ.incident _ _).mp hfo)

/-- Bounding candidates only uses the inclusion of the fixed matching. -/
theorem freeOpp_of_fixed (ρ : Restriction (m+b) m (n+b) n)
    (R : Finset (E (m+b) m)) (hR : ρ.fixed ⊆ R) (hb : b ≤ n)
    (w : Vtx (m+b) m) : (freeOpp R w).length ≤ 2*n := by
  have hd : ρ.fixed.card = m-n := (mem_filter.mp (fixed_layer ρ)).2.2
  have h := freeOpp_length_le ρ.valid w
  suffices (freeOpp R w).length ≤ (freeOpp ρ.fixed w).length by omega
  cases w <;> simp only [freeOpp,List.length_map,Finset.length_toList] <;>
    exact card_le_card (fun _ hx => mem_filter.mpr
      ⟨mem_univ _,fun f hf => (mem_filter.mp hx).2 f (hR hf)⟩)


set_option maxHeartbeats 1200000 in
/-- The full-board answers at any recovered subset of centers. The
decoder uses only the observed matching, the recovered subset and the
partner digits. The conclusion is uniform in the non-star tag rule. -/
theorem partners_supWit {W : Type} {ks kt D : ℕ} [NeZero (2*n)] (hb : b ≤ n)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hx : y.1.2 ∈ supportFamily n b ks kt D (fam y.1.1) (query y.1.1) (sat y.1.1)) :
    let wlog := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log
    let used := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀
    let S := TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest
    let Dt := EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) word
    let R := (enc Dt S y).1
    let T := y.1.2.map y.1.1.edge
    y.2 ∈ S.fictSet y.1.1 y.1.2 →
    ∀ a, ∀ C ⊆ ((centersAux (wlog y.1.1 y.1.2).reverse).map y.1.1.vertex).toFinset,
      C.card = a → readClassAnswers R C (classPartners (a := a) (2*n) R T C) = classAnswers T C := by
  intro wlog used S Dt R T hy a C hc he
  obtain ⟨st, -, -, hT, hw⟩ := supWit_state ks kt D fam query sat y.1 hx
  have hused : used y.1.1 y.1.2 = ends y.1.2 := by
    change (supWit ks kt D fam query sat y.1).used₀ = _
    rw [hw]
  have hst := supWit_treeStars ks kt D fam query sat y.1 hx
  have hat := supWit_star_at ks kt D fam query sat y.1 hx
  have hy' : y.2 ∈ transcripts CState.opts CState.next
      (s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length
      (s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)) := hy
  rw [hused] at hy'
  have hxs : ∀ w ∈ y.2, w ∉ ends y.1.2 := (cstate_fresh _ _ y.2 hy').2.1
  have hfirst := f1_ofLog (fun ρ _ => fam ρ) wlog used bit tagRest y hst
  have hn : ∀ e ∈ newCommits S y, e ∈ y.1.2 ∧ e ∉ logStars (wlog y.1.1 y.1.2).reverse := by
    intro e hm
    obtain ⟨ho,hg⟩ := List.mem_filter.mp hm
    refine ⟨hfirst.2 e ho, fun hs => ?_⟩
    simp [S,TreeSide.ofLog,TreeSide.ofCState,tagOf,hs] at hg
  have hR : y.1.1.fixed ⊆ R := fun _ h => mem_union_left _ (mem_union_left _ h)
  exact classPartners_read (map_edge_matching _ hT) (freeOpp_of_fixed _ _ hR hb) he
    (fun w h => readable_of_log y.1.1 hT hst hat hxs _ hn w (hc h))

end TheoremP.Mobius.Deferred
