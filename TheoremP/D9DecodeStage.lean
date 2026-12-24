module

public import TheoremP.D9MarkIdentify
public import TheoremP.D9TreeFact
public import TheoremP.D9FictDisj
public import TheoremP.D9H2TopLit

@[expose] public section

/-!
# The decoder assembled: `ρ′` plus the word determine every stage term

Prior art checked (23 Dec, 00:50 UTC): `D9MarkIdentify.identify_marked_full` (marked scan on the
full board), `D9TreeFact` (`tree_fact_disjoint`, and the stage facts `stage_candidate`,
`stage_cover`, `stage_cmts_disjoint`, `cmts_sub_E`), `D9MarkExtra.fict_avoid_stage`, all constant
seat; `D9HinjSplit.passE_of_eligible` (second seat) is the completeness pattern with
`covering ⊆ seg`, which does not hold when a covering edge is already in `P`, so the dense part
is redone below from `stage_cover`.  The lead asked for a new file `D9Identify`; that name is the
second seat's existing file (`firstPass`, `identify`), so this file is `D9DecodeStage`.  No other
seat's file is edited.

`stage_identified`: for any snapshot `x` of the root tree on the alive family `aliveFamily r Fb`,
any stage marker `x.log = pre ++ stage i :: suf`, and any fictitious transcript `l` of the
witness state `s₀ fam x.log used₀`, the decoder's marked full-board scan with

* `Pst = logP suf` (the decoded prefix), `seg = cmts pre` (every commitment since the stage, all
  of them in `ρ′`), no separate `Fc`, `Fi = fictSet` (the fictitious edges from the stage's first
  slot on), and the marks of `D9MarkIdentify`,

returns a base term `x' ∈ Fb` with `Term.pull r x' = fam[i]`, at the position whose alive count
is `i`.  Named inputs: **`FictDisj`** (`Disjoint Fi (denseD …)`) and the literal structure
**`hlit`** (`C(J)` avoids the covering edges of `J`, MS l. 9: `C(J)` is the non-dense part; the
same hypothesis as `passE_of_eligible`'s `hC`).  Nothing about `goodΩ` is used: the statement
holds for every restriction `r`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {M N m n : ℕ}

/-- The fictitious edges at slot positions `≥ k0` of a transcript `l` for centers `cs`. -/
def fictSet (cs l : List (Vtx m n)) (k0 : ℕ) : Finset (E m n) :=
  univ.filter fun e => ∃ kk, ∃ (h1 : kk < l.length) (h2 : kk < cs.length),
    k0 ≤ kk ∧ pairEdge cs[kk] l[kk] = some e

/-- **The decoder identifies every stage term on the full board.** -/
theorem stage_identified (r : Restriction M N m n) (Fb : List (Term M N))
    (Eset U : Finset (E m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k (aliveFamily r Fb) query sat fuel ⟨∅, ∅, 0, [], []⟩)
    (hlit : ∀ J ∈ aliveFamily r Fb, Disjoint J.C (covering Eset J))
    (used₀ : Finset (Vtx m n)) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ (aliveFamily r Fb) x.log used₀).slots.length (s₀ (aliveFamily r Fb) x.log used₀))
    {pre suf : List (Step m n)} {i : ℕ} (hsplit : x.log = pre ++ .stage i :: suf)
    (hFD : Disjoint (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
      (denseD Eset U (logP suf) (cmts pre))) :
    ∃ J, (aliveFamily r Fb)[i]? = some J ∧ ∃ kk x',
      firstPassB (passMFull r Eset U (logP suf) (cmts pre) ∅
        (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
        (marks Eset U (logP suf) (cmts pre) ∅
          (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
          ⟨logP suf, ∅, 0, [], []⟩ (aliveFamily r Fb))) Fb 0 = some (kk, x') ∧
      x' ∈ Fb ∧ Term.pull r x' = J ∧
      i = ((Fb.take kk).filter fun y => decide (Alive r y)).length := by
  set fam := aliveFamily r Fb
  set Fi := fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length
  have hI := root_inv Eset U fam k query sat fuel hx
  obtain ⟨J, hcJ⟩ := stage_candidate Eset U fam hI hsplit
  set st : State m n := ⟨logP suf, ∅, 0, [], []⟩
  have hc : candidate Eset U st fam 0 = some (i, J) := hcJ st rfl
  have hJ : fam[i]? = some J := by
    simpa using (TheoremP.Mobius.Leaves.cand_some Eset U st fam 0 i J hc).2.1
  have hel : Eligible Eset U st J := candidate_eligible Eset U st fam 0 (i, J) hc
  have hcov := stage_cover Eset U fam hI hsplit hJ
  have hJm : J ∈ fam := List.mem_of_getElem? hJ
  -- the true term passes on the actual edges
  have htrue : passE Eset U (logP suf) (cmts pre) J := by
    refine ⟨fun w hw => ?_, fun e he heE heU w hw h1 h2 => ?_, ?_⟩
    · obtain ⟨e, heE, h1, h2⟩ := hel.1 w hw
      have hce : e ∈ covering Eset J := mem_filter.2 ⟨heE, w, hw, h1, h2⟩
      refine ⟨e, ?_, h1, h2⟩
      rcases mem_union.1 (hcov hce) with h | h
      · by_cases hU : e ∈ U
        · exact mem_union_left _ (mem_inter.2 ⟨mem_inter.2 ⟨h, heE⟩, hU⟩)
        · exact absurd ⟨h, heE, hU⟩ (hel.2.1 e hce)
      · exact mem_union_right _ h
    · exact hel.2.1 e (mem_filter.2 ⟨heE, w, hw, h1, h2⟩) ⟨he, heE, heU⟩
    · exact disjoint_union_right.2 ⟨hel.2.2,
        stage_cmts_disjoint Eset U fam hI hsplit hJ (hlit J hJm)⟩
  -- the fictitious edges avoid `C(J)`
  have hX : Disjoint J.C (∅ ∪ Fi) := by
    rw [empty_union]
    refine disjoint_right.2 fun e he heC => ?_
    obtain ⟨kk, h1, h2, h0, hpe⟩ := (mem_filter.1 he).2
    have hrev : x.log.reverse = suf.reverse ++ .stage i :: pre.reverse := by
      rw [hsplit]; simp
    have := fict_avoid_stage fam x.log used₀ suf.reverse pre.reverse i hrev hl kk h0 h1 e hpe
    rw [hJ] at this
    exact this heC
  have hseg : cmts pre ⊆ Eset := cmts_sub_E Eset U fam hI hsplit
  obtain ⟨kk, x', h1, h2, h3, h4⟩ := identify_marked_full r Fb (Fc := ∅) (Fi := Fi) 0 0 i J hc rfl
    hseg (empty_subset _) htrue hX hFD
  exact ⟨J, hJ, kk, x', h1, h2, h3, by simpa using h4⟩

/-! ## `FictDisj` from the tree (`D9FictDisj.fict_disjoint_denseD` with the tree facts) -/

/-- **`FictDisj` at a snapshot**, for a counted support `T` of the snapshot and `used₀ = ends T`:
`denseD ⊆ P` and every star center has its answer in `P ⊆ T` (`D9TreeFact`), `P` is a matching
because `T ⊇ P` is. -/
theorem fictDisj_of_tree (Eset U : Finset (E m n)) (fam : List (Term m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩)
    {T : Finset (E m n)} (hT : T ∈ allSupports k x.P x.B) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ fam x.log (ends T)).slots.length (s₀ fam x.log (ends T)))
    {pre suf : List (Step m n)} {i : ℕ} (hsplit : x.log = pre ++ .stage i :: suf) :
    Disjoint (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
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

/-! ## `hlit`: `C(J)` avoids the dense vertices -/

/-- `C(J)` has no edge at a dense vertex (MS l. 9: `C(J)` is the non-dense part of `J`). -/
def CAvoidH {a c : ℕ} (J : Term a c) : Prop := ∀ e ∈ J.C, ∀ w ∈ J.H, ¬ At w e

lemma hlit_of_CAvoidH {a c : ℕ} (Eset : Finset (E a c)) {J : Term a c} (h : CAvoidH J) :
    Disjoint J.C (covering Eset J) := by
  refine disjoint_left.2 fun e he hc => ?_
  obtain ⟨-, w, hw, hat, -⟩ := mem_filter.1 hc
  exact h e he w hw hat

/-- **The bottom terms `termOf Jset Hs` (`D9H2TopLit`) have the literal structure.** -/
lemma CAvoidH_termOf {a c : ℕ} (Jset : Finset (E a c)) (Hs : Finset (Vtx a c)) :
    CAvoidH (TheoremP.Mobius.Leaves.termOf Jset Hs) := by
  intro e he w hw hat
  have := (mem_filter.1 he).2 w hw
  exact this (mem_filter.2 ⟨mem_univ _, hat⟩)

/-- The literal structure survives the restriction. -/
lemma CAvoidH_pull (r : Restriction M N m n) {x : Term M N} (h : CAvoidH x) :
    CAvoidH (Term.pull r x) := by
  intro e he w hw hat
  have he' : r.edge e ∈ x.C := by simpa [Term.pull, Restriction.residual] using he
  exact h _ he' _ ((mem_pullH r x w).1 hw) ((r.incident e w).2 hat)

/-- **`hlit` for the alive family**, from the literal structure of the base family. -/
theorem hlit_aliveFamily (r : Restriction M N m n) (Fb : List (Term M N)) (Eset : Finset (E m n))
    (hFb : ∀ x ∈ Fb, CAvoidH x) : ∀ J ∈ aliveFamily r Fb, Disjoint J.C (covering Eset J) := by
  intro J hJ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hJ
  exact hlit_of_CAvoidH Eset (CAvoidH_pull r (hFb x (List.mem_filter.1 hx).1))

/-- **The decoder identifies every stage term, with `FictDisj` and `hlit` discharged**: for a
counted support `T` of the snapshot, `used₀ = ends T`, and a base family with the literal
structure. -/
theorem stage_identified_tree (r : Restriction M N m n) (Fb : List (Term M N))
    (Eset U : Finset (E m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k (aliveFamily r Fb) query sat fuel ⟨∅, ∅, 0, [], []⟩)
    (hFb : ∀ y ∈ Fb, CAvoidH y)
    {T : Finset (E m n)} (hT : T ∈ allSupports k x.P x.B) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ (aliveFamily r Fb) x.log (ends T)).slots.length (s₀ (aliveFamily r Fb) x.log (ends T)))
    {pre suf : List (Step m n)} {i : ℕ} (hsplit : x.log = pre ++ .stage i :: suf) :
    ∃ J, (aliveFamily r Fb)[i]? = some J ∧ ∃ kk x',
      firstPassB (passMFull r Eset U (logP suf) (cmts pre) ∅
        (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
        (marks Eset U (logP suf) (cmts pre) ∅
          (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
          ⟨logP suf, ∅, 0, [], []⟩ (aliveFamily r Fb))) Fb 0 = some (kk, x') ∧
      x' ∈ Fb ∧ Term.pull r x' = J ∧
      i = ((Fb.take kk).filter fun y => decide (Alive r y)).length :=
  stage_identified r Fb Eset U k query sat fuel hx (hlit_aliveFamily r Fb Eset hFb) (ends T) hl
    hsplit (fictDisj_of_tree Eset U _ k query sat fuel hx hT hl hsplit)

end TheoremP.Mobius.Stage
