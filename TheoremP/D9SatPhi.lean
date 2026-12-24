module

public import TheoremP.D9StageCount
public import TheoremP.D9EdgeNet

@[expose] public section

/-!
# `hAs` and the saturation drop behind `hD`, for the potential `Φex`

Prior art checked (23 Dec, 01:00 UTC): `D9Potential` defines `Φex` and proves `hO`
(`phi_other`); `D9StageCount.hwords_of_sat` leaves `hD` (a saturation step lowers `Φex` by
`≥ δ`) and `hAs` (a stage step raises it by `≤ A`). No proof of either is on main, and no other
seat's file is edited.

The text: MixedSwitching (MS) at 31605cfd. l. 48: a saturated query frees `≥ n/16` exclusion
edges. l. 87: `≤ cn` is added per stage.

* `phi_stage`: a `stage i` step raises `Φex` by at most `|C(fam[i])|`. This holds on every list.
* **`hAs_of_card`**: `hAs` in `hwords_of_sat`'s form, if every term of every family has
  `|C| ≤ A`.
* `satDeg fam pre w`: the exclusion edges at `w` that are free after `pre`.
* `phi_sat`: a `sat w e` step with `e` at `w` lowers `Φex` by at least `satDeg fam pre w`. Every
  free exclusion edge at `w` stops being free once `e` covers `w`. This holds on every list.
* `treeSt_SA`, **`sat_at_witness`**: every saturation step `sat w e` of a witness log has `e` at
  `w`, from `starBlockSt`'s guard, via block lemmas that carry the step contents. This is the
  `At w e` half of `hpol`.
* `deg_count`, `phi_le_stages`, **`cap_inactive`**: a set of vertices that each have `≥ δ ≥ 256A`
  free exclusion edges at a prefix with `≤ k+1` stages has `≤ (k+1)/128 ≤ 2k` members. The
  `2k` cap of `satG` therefore never binds (lead's ruling, 23 Dec).
* `satDeg_step`, **`satDeg_run`**: a non-stage step whose edge misses `w` lowers `satDeg` at `w`
  by at most one, so a run `ss` of such steps lowers it by at most `|ss|`. This is the in-block
  loss behind `δ = thr − 2k`. `satDeg_block_answer`, **`satDeg_block_delta`**: the same at an
  answer inside a `starBlockSt` block (earlier answers in `P`, `FreeV P w`), for any family.
* **`hD_of_deg`**: `hD` in `hwords_of_sat`'s form, if along every witness log each saturation
  step `sat w e` has `e` at `w` and `satDeg ≥ δ` at its prefix. These are the saturation
  policy's two properties (MS l. 48), and they are left as hypotheses.

Written by Claude (Opus 5.5), project thread, account 1, 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

variable {m n b : ℕ}

lemma prefP_append_none {a c : ℕ} (pre : List (Step a c)) (s : Step a c)
    (h : stepP s = none) : prefP (pre ++ [s]) = prefP pre := by
  simp [prefP, List.filterMap_append, h]

lemma prefP_append_some {a c : ℕ} (pre : List (Step a c)) (s : Step a c) {e : E a c}
    (h : stepP s = some e) : e ∈ prefP (pre ++ [s]) := by
  simp [prefP, List.filterMap_append, h]

/-- **A stage step raises `Φex` by at most `|C(fam[i])|`.** -/
theorem phi_stage {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (i : ℕ) :
    Φex fam (pre ++ [.stage i]) ≤ Φex fam pre + ((fam[i]?.map (fun J : Term a c => J.C)).getD ∅).card := by
  unfold Φex
  rw [prefX_append, prefP_append_none pre _ rfl]
  have hX : stepX fam (.stage i) = (fam[i]?.map (fun J : Term a c => J.C)).getD ∅ := by
    simp only [stepX]
    cases fam[i]? <;> rfl
  rw [hX, filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

/-- **`hAs`**, in `hwords_of_sat`'s form, when every term of every family has `|C| ≤ A`. -/
theorem hAs_of_card {ι : Type} (ks k D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) (A : ℕ)
    (hC : ∀ i ρ, ∀ J ∈ F i ρ, J.C.card ≤ A) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isStageStep s = true → Φex (F i ρ) (pre ++ [s]) ≤ Φex (F i ρ) pre + A := by
  intro i ρ _ _ pre s _ _ hs
  cases s with
  | stage j =>
    refine (phi_stage (F i ρ) pre j).trans (Nat.add_le_add_left ?_ _)
    rcases hJ : (F i ρ)[j]? with _ | J
    · simp
    · simpa using hC i ρ J (List.mem_of_getElem? hJ)
  | _ => simp [isStageStep] at hs

/-- The exclusion edges at `w` that are free after `pre`. -/
def satDeg {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (w : Vtx a c) : ℕ :=
  ((prefX fam pre).filter fun e => freeE (prefP pre) e ∧ At w e).card

/-- **A saturation answer at `w` lowers `Φex` by at least the free exclusion degree of `w`.** -/
theorem phi_sat {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (w : Vtx a c)
    (e : E a c) (hat : At w e) :
    Φex fam (pre ++ [.sat w e]) + satDeg fam pre w ≤ Φex fam pre := by
  unfold Φex satDeg
  rw [prefX_append, stepX_other fam _ rfl, Finset.union_empty]
  set X := prefX fam pre
  set S := X.filter fun f => freeE (prefP pre) f
  set S' := X.filter fun f => freeE (prefP (pre ++ [.sat w e])) f
  set Aw := X.filter fun f => freeE (prefP pre) f ∧ At w f
  have heP : e ∈ prefP (pre ++ [.sat w e]) := prefP_append_some pre _ rfl
  have hsub : S' ⊆ S \ Aw := by
    intro f hf
    rw [mem_filter] at hf
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨hf.1, freeE_mono (prefP_append pre _) hf.2⟩, ?_⟩
    intro hA
    have hAw := (mem_filter.1 hA).2.2
    rcases w with v | c'
    · exact hf.2.1 e heP (by simp only [At] at hat hAw ⊢; rw [hat, hAw])
    · exact hf.2.2 e heP (by simp only [At] at hat hAw ⊢; rw [hat, hAw])
  have hAS : Aw ⊆ S := fun f hf => by
    rw [mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.1⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset hAS] at this
  have := card_le_card hAS
  omega

/-- **`hD`**, in `hwords_of_sat`'s form, from the saturation policy's two properties along
every witness log: each saturation step `sat w e` has `e` at `w`, and its prefix gives `w` at
least `δ` free exclusion edges (MS l. 48). -/
theorem hD_of_deg {ι : Type} (ks k D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) (δ : ℕ)
    (hpol : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre w e suf, pre ++ .sat w e :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      At w e ∧ δ ≤ satDeg (F i ρ) pre w) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = true → Φex (F i ρ) (pre ++ [s]) + δ ≤ Φex (F i ρ) pre := by
  intro i ρ T hT pre s suf hlog hs
  cases s with
  | sat w e =>
    obtain ⟨hat, hδ⟩ := hpol i ρ T hT pre w e suf hlog
    have := phi_sat (F i ρ) pre w e hat
    omega
  | _ => simp [isSatStep] at hs

/-! ## The `|C|` bound on the stage families -/

/-- Pulling a term back does not enlarge its diffuse set. -/
lemma card_pull_C {a b' m' n' : ℕ} (r : Restriction a b' m' n') (J : Term a b') :
    (Term.pull r J).C.card ≤ J.C.card := by
  show (r.residual J.C).card ≤ J.C.card
  unfold Restriction.residual
  rw [card_preimage]; exact card_filter_le _ _

/-- Every term of an alive family has `|C|` at most the base family's bound. -/
lemma aliveFamily_C {a b' m' n' : ℕ} (r : Restriction a b' m' n') (Fb : List (Term a b'))
    (A : ℕ) (hA : ∀ x ∈ Fb, x.C.card ≤ A) : ∀ J ∈ aliveFamily r Fb, J.C.card ≤ A := by
  intro J hJ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hJ
  exact (card_pull_C r x).trans (hA x (List.mem_filter.1 hx).1)

/-- **`hAs` on `stageFamNet`**, from `|C| ≤ A` on the fixed base families `FbNet`. -/
theorem hAs_stageFamNet {p d : ℕ} {σ ι₀ : Type} [LinearOrder ι₀] (r : ℕ) (G : Net p σ ι₀ d)
    (mk : ι₀ → Finset (E (m+b) m)) (Hb : ι₀ → Finset (Vtx (m+b) m)) (ks k D : ℕ)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) (A : ℕ)
    (hC : ∀ i, ∀ x ∈ FbNet r G mk Hb i, x.C.card ≤ A) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (stageFamNet r G mk Hb ρ i) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf =
        (supWit ks k D (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).log.reverse →
      isStageStep s = true →
        Φex (stageFamNet r G mk Hb ρ i) (pre ++ [s]) ≤ Φex (stageFamNet r G mk Hb ρ i) pre + A :=
  hAs_of_card ks k D (fun i ρ => stageFamNet r G mk Hb ρ i) query sat A
    (fun i ρ => aliveFamily_C ρ _ A (hC i))

/-! ## Along the tree: every saturation answer is at its own vertex -/

/-- A step is good if it is a saturation answer `sat w e` only with `e` at `w`. -/
def SatGood {a c : ℕ} (s : Step a c) : Prop := ∀ w e, s = .sat w e → At w e

/-- Every step of the log is good. -/
def SatLog {a c : ℕ} (l : List (Step a c)) : Prop := ∀ s ∈ l, SatGood s

lemma SatLog.cons {a c : ℕ} {s : Step a c} {l : List (Step a c)} (hs : SatGood s)
    (hl : SatLog l) : SatLog (s :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hs
  · exact hl x hx

section Tree
variable {a c : ℕ} (Eset U : Finset (E a c)) (k : ℕ)

lemma commitSt_SA {K : State a c → StList a c} (hK : ∀ s, SatLog s.log → ∀ x ∈ K s, SatLog x.log) :
    ∀ (es : List (E a c)) (st : State a c), SatLog st.log → ∀ x ∈ commitSt es st K, SatLog x.log
  | [], st, h => hK st h
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs
    · exact commitSt_SA hK es st h
    · exact commitSt_SA hK es _ (SatLog.cons (fun w e' h' => by cases h') h)

lemma starBlockSt_SA (isSat : Bool) {K : State a c → StList a c}
    (hK : ∀ s, SatLog s.log → ∀ x ∈ K s, SatLog x.log) :
    ∀ (ws : List (Vtx a c)) (st : State a c), SatLog st.log →
      ∀ x ∈ starBlockSt Eset isSat ws st K, SatLog x.log
  | [], st, h => hK st h
  | w :: ws, st, h => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · have hg : SatLog ((if isSat then Step.sat w e else Step.star w e) :: st.log) := by
          refine SatLog.cons ?_ h
          intro w' e' h'
          cases isSat
          · simp at h'
          · simp only [if_true, Step.sat.injEq] at h'
            obtain ⟨rfl, rfl⟩ := h'
            exact h1.1
        by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hx
          subst hx; exact hg
        · simp only [if_pos h1, if_neg h2] at hx
          exact starBlockSt_SA isSat hK ws _ hg x hx
      · simp [if_neg h1] at hx
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_SA isSat hK ws st h

lemma testBlockSt_SA {K : State a c → StList a c}
    (hK : ∀ s, SatLog s.log → ∀ x ∈ K s, SatLog x.log) :
    ∀ (es : List (E a c)) (st : State a c), SatLog st.log →
      ∀ x ∈ testBlockSt Eset k es st K, SatLog x.log
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State a c, SatLog st'.log → ∀ x ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), SatLog x.log := by
      intro st' h' x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h'
      · split_ifs at hx
        · simp at hx
        · exact testBlockSt_SA hK es _ (SatLog.cons (fun _ _ h => by cases h) h') x hx
    have g : ∀ s : Step a c, (∀ w e, s ≠ .sat w e) → SatLog (s :: st.log) :=
      fun s hs => SatLog.cons (fun w e h' => absurd h' (hs w e)) h
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_SA hK es st h
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]
      exact hnext _ (g (.force e) (fun _ _ h => by cases h))
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]; exact hnext _ (g (.absent e) (fun _ _ h => by cases h))
    rw [if_neg c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (g (.absent e) (fun _ _ h => by cases h)) x hx
    · exact hnext _ (g (.present e) (fun _ _ h => by cases h)) x hx

lemma endBlockSt_SA {K : State a c → StList a c}
    (hK : ∀ s, SatLog s.log → ∀ x ∈ K s, SatLog x.log) (st : State a c) (h : SatLog st.log) :
    ∀ x ∈ endBlockSt k K st, SatLog x.log := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · split_ifs at hx
    · simp at hx
    · exact hK _ (SatLog.cons (fun _ _ h => by cases h) h) x hx

/-- **Every state of the tree has only good saturation steps.** -/
theorem treeSt_SA (family : List (Term a c))
    (query : State a c → Term a c → List (Vtx a c)) (sat : State a c → List (Vtx a c)) :
    ∀ (fuel : ℕ) (st0 : State a c), SatLog st0.log →
      ∀ x ∈ treeSt Eset U k family query sat fuel st0, SatLog x.log
  | 0, st0, h => by intro x hx; simp [treeSt] at hx; subst hx; exact h
  | fuel+1, st0, h0 => by
    simp only [treeSt]
    refine starBlockSt_SA Eset true ?_ _ st0 h0
    intro sA hA
    refine endBlockSt_SA k ?_ sA hA
    intro st hst x hx
    revert hx
    cases hc : candidate Eset U st family 0 with
    | none => intro hx; simp at hx; subst hx; exact hst
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hx
      try dsimp only at hx
      refine commitSt_SA ?_ _ _ (SatLog.cons (fun _ _ h => by cases h) hst) x hx
      intro s1 h1
      refine endBlockSt_SA k ?_ s1 h1
      intro st1 h1'
      refine starBlockSt_SA Eset false ?_ _ st1 h1'
      intro sS hS
      refine endBlockSt_SA k ?_ sS hS
      intro st2 h2
      refine testBlockSt_SA Eset k ?_ _ st2 h2
      intro sT hT
      refine endBlockSt_SA k ?_ sT hT
      intro st3 h3 y hy
      split_ifs at hy
      · simp at hy; subst hy; exact h3
      · exact treeSt_SA family query sat fuel { st3 with stage := st3.stage + 1, processed := J :: st3.processed } h3 y hy

end Tree

/-- **The `At w e` half of `hpol`**, along every witness log. -/
theorem sat_at_witness {ι : Type} (ks k D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre w e suf, pre ++ .sat w e :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      At w e := by
  intro i ρ T hT pre w e suf hl
  obtain ⟨-, ⟨p, hp, -, hlog⟩, -⟩ :=
    supWit_used_final (n := n) (b := b) ks k D (F i) query sat ⟨ρ, T⟩ hT
  have hSA := treeSt_SA p.1.1 p.1.2 k (F i ρ) (query ρ) (sat ρ) (k+1) ⟨∅, ∅, 0, [], []⟩
    (by intro s hs; simp at hs) p.2 hp
  have hmem : Step.sat w e ∈ (supWit ks k D (F i) query sat ⟨ρ, T⟩).log := by
    rw [← List.mem_reverse, ← hl]; simp
  rw [hlog] at hmem
  exact hSA _ hmem w e rfl

/-! ## The degree half of `hpol`: loss inside a saturation block -/

lemma prefP_append_eq {a c : ℕ} (pre : List (Step a c)) (s : Step a c) {e : E a c}
    (h : stepP s = some e) : prefP (pre ++ [s]) = insert e (prefP pre) := by
  ext f
  simp [prefP, List.filterMap_append, h, or_comm]

/-- **One step lowers the free exclusion degree of `w` by at most one**, if it is not a stage
step and its edge, if any, is not at `w`. -/
theorem satDeg_step {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (s : Step a c)
    (w : Vtx a c) (hs : isStageStep s = false) (hP : ∀ e, stepP s = some e → ¬ At w e) :
    satDeg fam pre w ≤ satDeg fam (pre ++ [s]) w + 1 := by
  unfold satDeg
  rw [prefX_append, stepX_other fam s hs, Finset.union_empty]
  set X := prefX fam pre
  rcases hse : stepP s with _ | e
  · rw [prefP_append_none pre s hse]; omega
  · rw [prefP_append_eq pre s hse]
    have hne := hP e hse
    set Old := X.filter fun f => freeE (prefP pre) f ∧ At w f
    set New := X.filter fun f => freeE (insert e (prefP pre)) f ∧ At w f
    -- the only edge lost is the one from `w` to the far end of `e`
    have hsub : Old \ New ⊆ ({(match w with | .inl r => (r, e.2) | .inr c' => (e.1, c'))} :
        Finset (E a c)) := by
      intro f hf
      rw [mem_sdiff, mem_filter, mem_filter] at hf
      obtain ⟨⟨hfX, hfree, hat⟩, hnot⟩ := hf
      rw [mem_singleton]
      by_contra hfe
      apply hnot
      refine ⟨hfX, ⟨fun g hg => ?_, fun g hg => ?_⟩, hat⟩
      · rcases mem_insert.1 hg with rfl | hg
        · rcases w with r | c'
          · simp only [At] at hat hne
            intro h1; simp only [At] at h1; exact hne (h1.trans hat)
          · simp only [At] at hat hne
            intro h1; apply hfe; simp only [At] at h1; exact Prod.ext h1.symm hat
        · exact hfree.1 g hg
      · rcases mem_insert.1 hg with rfl | hg
        · rcases w with r | c'
          · simp only [At] at hat hne
            intro h1; apply hfe; simp only [At] at h1; exact Prod.ext hat h1.symm
          · simp only [At] at hat hne
            intro h1; simp only [At] at h1; exact hne (h1.trans hat)
        · exact hfree.2 g hg
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have h2 : Old.card ≤ (Old \ New).card + New.card := by
      have := card_sdiff_add_card_inter Old New
      have h3 : (Old ∩ New).card ≤ New.card := card_le_card inter_subset_right
      omega
    omega

/-- **Loss inside a block**: after a run `ss` of non-stage steps whose edges miss `w`, the free
exclusion degree of `w` has dropped by at most `|ss|`. So a vertex saturated at the start of
its block, with threshold `thr`, still has `≥ thr − |ss|` free exclusion edges at its own
answer's prefix. In `treeSt`, `ss` is the earlier answers of the block, so `|ss| ≤ 2k` by
`hsatL`, which gives `δ = thr − 2k`. -/
theorem satDeg_run {a c : ℕ} (fam : List (Term a c)) (w : Vtx a c) :
    ∀ (ss pre : List (Step a c)), (∀ s ∈ ss, isStageStep s = false) →
      (∀ s ∈ ss, ∀ e, stepP s = some e → ¬ At w e) →
      satDeg fam pre w ≤ satDeg fam (pre ++ ss) w + ss.length
  | [], pre, _, _ => by simp
  | s :: ss, pre, h1, h2 => by
    have hs := satDeg_step fam pre s w (h1 s (List.mem_cons_self ..)) (h2 s (List.mem_cons_self ..))
    have ih := satDeg_run fam w ss (pre ++ [s]) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    rw [List.append_assoc, List.singleton_append] at ih
    simp only [List.length_cons]
    omega

/-- **The answer at `w` inside a saturation block.** Suppose that at the block start the log is
`l₀`, and at the moment of the answer at `w` the log is `blk ++ l₀`. Here `blk` is the block's
earlier answers: non-stage steps whose edges are in `P`, and `starBlockSt` puts each one in `P`.
Since `starBlockSt` answers at `w` only when `FreeV P w`, those edges miss `w`. Then the free
exclusion degree of `w` at the answer's prefix is at least its degree at the block start minus
`|blk|`. This holds for any family, in particular for the τ-filtered `stageFamL r (netBaseD …) ρ i`
that `d9_phpSD` uses. -/
theorem satDeg_block_answer {a c : ℕ} (fam : List (Term a c)) (l₀ blk : List (Step a c))
    (P : Finset (E a c)) (w : Vtx a c) (hst : ∀ s ∈ blk, isStageStep s = false)
    (hP : ∀ s ∈ blk, ∀ e, stepP s = some e → e ∈ P) (hfree : ∀ e ∈ P, ¬ At w e) :
    satDeg fam l₀.reverse w ≤ satDeg fam (blk ++ l₀).reverse w + blk.length := by
  have h := satDeg_run fam w blk.reverse l₀.reverse
    (fun s hs => hst s (List.mem_reverse.1 hs))
    (fun s hs e he => hfree e (hP s (List.mem_reverse.1 hs) e he))
  rw [List.length_reverse] at h
  rwa [List.reverse_append]

/-- With the threshold `thr` checked at the block start and at most `2k` answers per block, the
answer's prefix has `thr − 2k ≤ satDeg`: the `δ = thr − 2k` of `hpol`. -/
theorem satDeg_block_delta {a c : ℕ} (fam : List (Term a c)) (l₀ blk : List (Step a c))
    (P : Finset (E a c)) (w : Vtx a c) (thr k : ℕ) (hst : ∀ s ∈ blk, isStageStep s = false)
    (hP : ∀ s ∈ blk, ∀ e, stepP s = some e → e ∈ P) (hfree : ∀ e ∈ P, ¬ At w e)
    (hthr : thr ≤ satDeg fam l₀.reverse w) (hlen : blk.length ≤ 2 * k) :
    thr - 2 * k ≤ satDeg fam (blk ++ l₀).reverse w := by
  have := satDeg_block_answer fam l₀ blk P w hst hP hfree
  omega

/-! ## `cap_inactive`: the `2k` cap of `satG` never binds -/

/-- Each edge is at two vertices, so a set of vertices with degree `≥ δ` in `X` has
`δ · |S| ≤ 2 |X|`. -/
lemma deg_count {a c : ℕ} (X : Finset (E a c)) (S : Finset (Vtx a c)) (δ : ℕ)
    (h : ∀ w ∈ S, δ ≤ (X.filter fun e => At w e).card) : δ * S.card ≤ 2 * X.card := by
  calc δ * S.card = ∑ _w ∈ S, δ := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ S, (X.filter fun e => At w e).card := sum_le_sum h
    _ = ∑ e ∈ X, (S.filter fun w => At w e).card := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ _e ∈ X, 2 := sum_le_sum fun e _ => by
        have hsub : (S.filter fun w => At w e) ⊆ {Sum.inl e.1, Sum.inr e.2} := by
          intro w hw
          rw [mem_filter] at hw
          rcases w with v | c'
          · simp only [At] at hw; simp [hw.2]
          · simp only [At] at hw; simp [hw.2]
        exact (card_le_card hsub).trans (card_le_two)
    _ = 2 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **`Φex` is at most `A` per stage step**, when every term has `|C| ≤ A`. This holds on every
list. -/
theorem phi_le_stages {a c : ℕ} (fam : List (Term a c)) (A : ℕ)
    (hC : ∀ J ∈ fam, J.C.card ≤ A) (pre : List (Step a c)) :
    Φex fam pre ≤ A * pre.countP isStageStep := by
  induction pre using List.reverseRecOn with
  | nil => simp [phi_nil]
  | append_singleton l s ih =>
    rw [List.countP_append]
    cases hs : isStageStep s
    · have := phi_other fam l s hs
      simp only [List.countP_singleton, hs]
      simp; omega
    · cases s with
      | stage i =>
        have h1 := phi_stage fam l i
        have h2 : ((fam[i]?.map (fun J : Term a c => J.C)).getD ∅).card ≤ A := by
          rcases hJ : fam[i]? with _ | J
          · simp
          · simpa using hC J (List.mem_of_getElem? hJ)
        simp only [List.countP_singleton, hs]
        simp only [if_true, mul_add, mul_one]; omega
      | _ => simp [isStageStep] at hs

/-- **`cap_inactive`, counting form.** At a log prefix with at most `k + 1` stage steps, and
when every term has `|C| ≤ A`, a set `S` of vertices that each have at least `δ ≥ 256 A > 0`
free exclusion edges has at most `(k+1)/128` members, so fewer than `2k` once `k ≥ 1`. The
text's saturated set therefore fits under `satG`'s cap, and the cap never binds. -/
theorem cap_inactive {a c : ℕ} (fam : List (Term a c)) (A δ k : ℕ) (hA : 0 < A)
    (hδ : 256 * A ≤ δ) (hC : ∀ J ∈ fam, J.C.card ≤ A) (pre : List (Step a c))
    (hst : pre.countP isStageStep ≤ k + 1) (hk : 1 ≤ k) (S : Finset (Vtx a c))
    (hS : ∀ w ∈ S, δ ≤ satDeg fam pre w) : S.card ≤ 2 * k := by
  set X := (prefX fam pre).filter fun e => freeE (prefP pre) e
  have hdeg : ∀ w ∈ S, δ ≤ (X.filter fun e => At w e).card := by
    intro w hw
    have := hS w hw
    unfold satDeg at this
    rwa [filter_filter] at *
  have h1 := deg_count X S δ hdeg
  have h2 : X.card ≤ A * (k + 1) :=
    (phi_le_stages fam A hC pre).trans (Nat.mul_le_mul_left _ hst)
  have h3 : 256 * A * S.card ≤ 2 * (A * (k + 1)) :=
    (Nat.mul_le_mul_right _ hδ).trans (h1.trans (Nat.mul_le_mul_left _ h2))
  have h4 : 128 * S.card ≤ k + 1 := by
    have : A * (128 * S.card) ≤ A * (k + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hA
  omega

/-! ## The saturation query gated to `goodΩ` (rule 1 of the lead's ruling) -/

/-- The saturation query gated to `Ω'` (empty off it, as `queryG`) and capped at `2k` vertices. -/
def satG (Ω' : Finset (Restriction (m+b) m (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) (k : ℕ) :
    Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n) :=
  fun ρ st => if ρ ∈ Ω' then (sat ρ st).take (2 * k) else []

/-- **`hsatL` for every `ρ`**, in `d9_main`'s form, for the gated, capped query. -/
theorem hsatL_satG (Ω' : Finset (Restriction (m+b) m (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) (k : ℕ) :
    ∀ ρ st, (satG Ω' sat k ρ st).length ≤ 2 * k := by
  intro ρ st
  unfold satG
  split_ifs
  · exact List.length_take_le _ _
  · simp

/-- Every vertex of the gated query passes the underlying query on `Ω'`. -/
lemma mem_satG {Ω' : Finset (Restriction (m+b) m (n+b) n)}
    {sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)} {k : ℕ}
    {ρ : Restriction (m+b) m (n+b) n} {st : State (n+b) n} {w : Vtx (n+b) n}
    (h : w ∈ satG Ω' sat k ρ st) : ρ ∈ Ω' ∧ w ∈ sat ρ st := by
  unfold satG at h
  split_ifs at h with hρ
  · exact ⟨hρ, List.mem_of_mem_take h⟩
  · simp at h

end TheoremP.Mobius.Stage
