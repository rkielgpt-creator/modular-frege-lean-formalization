module

public import TheoremP.D9OrdinaryStage

@[expose] public section

/-!
# A global correction budget

All stages on one transcript can use the same set of potential mark
edges, namely all fictitious edges of the transcript. Thus a previously
learned mark can be kept permanently, also when its slot is past.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
set_option maxHeartbeats 1600000

variable {m n b : ℕ} {γ : Type} {r : ℕ}

private lemma stronger_first {p q : Term m n → Prop} (hq : ∀ X, q X → p X) :
    ∀ (xs : List (Term m n)) (a j : ℕ) (X : Term m n),
      firstPassB p xs a = some (j,X) → p X ∧ (q X → firstPassB q xs a = some (j,X)) := by
  intro xs
  induction xs with
  | nil => intro a j X h; simp [firstPassB] at h
  | cons Y xs ih =>
    intro a j X h
    rw [firstPassB] at h
    split at h
    · rename_i hy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hy,fun h' => by rw [firstPassB,ite_eq_left h']⟩
    · rename_i hy
      exact ⟨(ih _ _ _ h).1,fun h' => by
        rw [firstPassB,ite_eq_right (mt (hq _) hy)]
        exact (ih _ _ _ h).2 h'⟩

private theorem all_disjoint (Eset U : Finset (E m n)) (fam : List (Term m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩)
    {T : Finset (E m n)} (hT : T ∈ allSupports k x.P x.B) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ fam x.log (ends T)).slots.length (s₀ fam x.log (ends T)))
    {pre suf : List (Step m n)} {i : ℕ} (hsplit : x.log = pre ++ .stage i :: suf) :
    Disjoint (fictSet (centersAux x.log.reverse) l 0)
      (denseD Eset U (logP suf) (cmts pre)) := by
  have hI := root_inv Eset U fam k query sat fuel hx
  obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
  obtain ⟨B', -, hTe⟩ := mem_image.1 hT1
  have hPT : x.P ⊆ T := hTe ▸ subset_union_left
  have hPl : x.P = logP pre ∪ logP (Step.stage i :: suf) := by rw [hI.1.1, hsplit, logP_append]
  refine fict_disjoint_denseD fam x.log T hl (P := x.P) ?_ (IsMatching.mono hPT hT2.1) ?_ ?_
  · intro e he
    rw [hPl]
    unfold denseD at he
    rcases mem_union.1 he with h | h
    · exact mem_union_right _ (by simpa [logP] using (mem_inter.1 (mem_inter.1 h).1).1)
    · exact mem_union_left _ (cmts_sub_logP pre h)
  · intro kk hk
    obtain ⟨f, hf, hat⟩ := star_center Eset U fam hI (List.getElem_mem hk)
    exact ⟨f, hf, hPT hf, hat⟩
  · intro e he
    obtain ⟨kk, h1, h2, -, hpe⟩ := (mem_filter.1 he).2
    exact ⟨kk, h1, hpe⟩

variable (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))

theorem at_snapshot_all (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (ρ : Restriction (m+b) m (n+b) n) (Eset U : Finset (E (n+b) n)) (k : ℕ)
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n))
    {x : State (n+b) n}
    (hx : x ∈ treeSt Eset U k (c.family r Lb i ρ) query sat (k+1) ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E (n+b) n)} (hT : T ∈ allSupports k x.P x.B)
    {l : List (Vtx (n+b) n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ (c.family r Lb i ρ) x.log (ends T)).slots.length
      (s₀ (c.family r Lb i ρ) x.log (ends T)))
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : x.log = pre ++ .stage j :: suf) :
    let image := ρ.extend (cmts x.log ∪ fictSet (centersAux x.log.reverse) l 0)
    let M := fictSet (centersAux x.log.reverse) l 0
    let v := observed ρ image Eset U suf
    ∃ q Y, v.scan (M.map ρ.edge) (fixedList r Lb i) = some (q,Y) ∧
      sourceAt c Lb i ρ j = some Y := by
  intro image M v
  let Fi := fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length
  let Fb := tagged c Lb i ρ
  let M₀ := localMarks Eset U (c.family r Lb i ρ) x.log l pre suf
  let p₀ := passMFull ρ Eset U (logP suf) (cmts pre) ∅ Fi M₀
  let p := passMFull ρ Eset U (logP suf) (cmts pre) ∅ Fi M
  have hsp : x.log = (pre ++ [.stage j]) ++ suf := by
    simpa only [List.append_assoc,List.singleton_append] using hs
  have hp : peel image ((cmts suf).map ρ.edge) ((centersAux suf.reverse).map ρ.vertex) =
      ρ.extend (cmts pre ∪ Fi) := by
    simpa only [cmts_concat,cmts,Finset.union_empty] using
      peel_tree ρ Eset U _ k query sat hx hT hl hsp
  obtain ⟨J,hJ,q,X,hscan,_,hpull,hj⟩ := stage_identified_tree ρ Fb Eset U k query sat (k+1)
    hx (tagged_avoids c Lb i hL ρ) hT hl hs
  change firstPassB p₀ Fb 0 = some (q,X) at hscan
  have hsub : M₀ ⊆ M := by
    intro e he
    have hfi : e ∈ Fi := marks_sub _ he
    obtain ⟨kk,h1,h2,_,hpe⟩ := (mem_filter.mp hfi).2
    exact mem_filter.mpr ⟨mem_univ _,kk,h1,h2,Nat.zero_le _,hpe⟩
  have hmono : ∀ Z, p Z → p₀ Z := fun _ h =>
    ⟨h.1.mono (ρ.extend_mono (sdiff_subset_sdiff Subset.rfl hsub)), h.2⟩
  obtain ⟨hpass,hstrong⟩ := stronger_first hmono _ _ _ _ hscan
  have hal : Alive ρ X := by
    by_contra hn
    exact killed_not_passMFull ρ X hn _ _ _ _ _ _ _ hpass
  have h₀ := (passM_pull ρ X hal Eset U (logP suf) (cmts pre) ∅ Fi M₀).mp hpass
  rw [hpull] at h₀
  have hscan : firstPassB p Fb 0 = some (q,X) := by
    apply hstrong
    apply (passM_pull ρ X hal Eset U (logP suf) (cmts pre) ∅ Fi M).mpr
    rw [hpull]
    refine ⟨?_,h₀.2⟩
    have hd := all_disjoint Eset U _ k query sat _ hx hT hl hs
    let fam := c.family r Lb i ρ
    have hI := root_inv Eset U fam k query sat _ hx
    obtain ⟨J', hcJ⟩ := stage_candidate Eset U fam hI hs
    let st : State (n+b) n := ⟨logP suf, ∅, 0, [], []⟩
    have hc : candidate Eset U st fam 0 = some (j, J') := hcJ st rfl
    have hJ' : fam[j]? = some J' := by
      simpa using (Leaves.cand_some Eset U st fam 0 j J' hc).2.1
    have he : J' = J := Option.some.inj (hJ'.symm.trans hJ)
    rw [he] at hc
    have hel : Eligible Eset U st J := candidate_eligible Eset U st fam 0 (j,J) hc
    have hcov := stage_cover Eset U fam hI hs hJ
    intro w hw
    obtain ⟨e,heE,h1,h2⟩ := hel.1 w hw
    have hce : e ∈ covering Eset J := mem_filter.mpr ⟨heE,w,hw,h1,h2⟩
    have heD : e ∈ denseD Eset U (logP suf) (cmts pre) := by
      rcases mem_union.mp (hcov hce) with h | h
      · by_cases hU : e ∈ U
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨h,heE⟩,hU⟩)
        · exact absurd ⟨h,heE,hU⟩ (hel.2.1 e hce)
      · exact mem_union_right _ h
    refine ⟨e,mem_sdiff.mpr ⟨?_,fun hm => disjoint_left.mp hd hm heD⟩,h1,h2⟩
    rcases mem_union.mp heD with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ h))
  refine ⟨q,X.clean,?_,?_⟩
  · have hv : ∀ J, v.accept (M.map ρ.edge) J ↔ p J :=
      visible_test ρ image Eset U suf _ _ _ hp
    have heq : Fb.map Term.clean = (fixedList r Lb i).map Term.clean :=
      c.clean_oddFN ρ (2^r) i.2 (Lb i.1)
    rw [View.scan, ← heq, clean_scan v _ p hv, hscan]
    rfl
  · have ha : ∀ Y, p Y → Alive ρ Y := fun Y h => by
      by_contra hY
      exact killed_not_passMFull ρ Y hY _ _ _ _ _ _ _ h
    have hat := first_clean_at ρ ha Fb 0 q X hscan
    rw [Nat.sub_zero] at hat
    rw [sourceAt,hj]
    exact congrArg (Option.map Term.clean) hat

end TheoremP.Mobius.Stage.Ordinary
