module

public import TheoremP.D9Potential
public import TheoremP.D9StageInv

@[expose] public section

/-!
# `hstage`: a witness log has at most `|T| + 1` stage steps (MS l. 87)

Prior art checked (22 Dec, 23:55 UTC): `D9StageInv.progress` (thread "Finish the formal
stronger-exponent theorem") proves, at the level of states, that a stage that does not decide
its term adds an edge to `P`, and `candidate_eligible` that the candidate is eligible; they are
used there for `tree`, not for the cut-state lists `treeSt`.  No stage count of a log exists on
main.  `D9StageInv` is not edited; its two lemmas are used as they are.

The text: MixedSwitching (MS) at 31605cfd, l. 87: "The sum of processed stages is at most
`j+1`."  The reason: a stage that does not decide its term commits, answers or tests some edge
into `P` (`progress`), so every stage but the last adds an edge, and `P ⊆ T`.

* `Gr st s`: `P` grows from `st` to `s` and no stage step is added.  Block lemmas for
  `commitSt`, `starBlockSt`, `testBlockSt`, `endBlockSt`: a property of the states the block
  emits and of everything its continuation emits from `Gr`-later states holds of the block's
  output (`commitSt_R` also hands the continuation the committed edges in `P`).
* `treeSt_stage`: if `#stage(st₀.log) ≤ |st₀.P|`, every state of `treeSt … fuel st₀` has
  `#stage ≤ |P| + 1`.
* `hstage_witness`: `hwords_of_potential`'s `hstage`, along every witness log.
* `hwords_of_sat`: `hwords` with `Φ = Φex` (D9Potential), `hO` and `hstage` discharged; left:
  `hD`, `hAs` (third seat) and the tag-2 rule.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

variable {m n b : ℕ}

/-- Stage steps of a log. -/
abbrev stCnt (l : List (Step m n)) : ℕ := l.countP isStageStep

/-- `P` grows and no stage step is added. -/
def Gr (st s : State m n) : Prop := st.P ⊆ s.P ∧ stCnt s.log = stCnt st.log

lemma Gr.refl (st : State m n) : Gr st st := ⟨Subset.rfl, rfl⟩

lemma Gr.trans {a b c : State m n} (h : Gr a b) (h' : Gr b c) : Gr a c :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma Gr.step {st : State m n} (s : Step m n) (hs : isStageStep s = false) (P' B' : Finset (E m n))
    (g : ℕ) (pr : List (Term m n)) (hP : st.P ⊆ P') : Gr st ⟨P', B', g, pr, s :: st.log⟩ :=
  ⟨hP, by simp [stCnt, List.countP_cons, hs]⟩

variable (R : State m n → Prop)

lemma commitSt_R {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n),
      (∀ s, Gr st s → (∀ e ∈ es, e ∈ s.P) → ∀ x ∈ K s, R x) →
      ∀ x ∈ commitSt es st K, R x
  | [], st, h => h st (Gr.refl st) (by simp)
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs with he
    · refine commitSt_R es st fun s hs hes => h s hs ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs.1 he
      · exact hes f hf
    · refine commitSt_R es _ fun s hs hes => h s ((Gr.step (.commit e) rfl _ _ _ _
        (subset_insert _ _)).trans hs) ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs.1 (mem_insert_self _ _)
      · exact hes f hf

variable (Eset U : Finset (E m n)) (k : ℕ)

lemma starBlockSt_R (isSat : Bool) {K : State m n → StList m n} :
    ∀ (ws : List (Vtx m n)) (st : State m n), (∀ s, Gr st s → R s) →
      (∀ s, Gr st s → ∀ x ∈ K s, R x) → ∀ x ∈ starBlockSt Eset isSat ws st K, R x
  | [], st, _, hK => hK st (Gr.refl st)
  | w :: ws, st, hR, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      have hg : Gr st ⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ :=
        Gr.step _ (by cases isSat <;> rfl) _ _ _ _ (subset_insert _ _)
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hx
          exact hx ▸ hR _ hg
        · simp only [if_pos h1, if_neg h2] at hx
          exact starBlockSt_R isSat ws _ (fun s hs => hR s (hg.trans hs))
            (fun s hs => hK s (hg.trans hs)) x hx
      · simp [if_neg h1] at hx
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_R isSat ws st hR hK

lemma testBlockSt_R {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n), (∀ s, Gr st s → R s) →
      (∀ s, Gr st s → ∀ x ∈ K s, R x) → ∀ x ∈ testBlockSt Eset k es st K, R x
  | [], st, _, hK => hK st (Gr.refl st)
  | e :: es, st, hR, hK => by
    have hnext : ∀ st' : State m n, Gr st st' → ∀ x ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), R x := by
      intro st' h' x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hR _ h'
      · split_ifs at hx
        · simp at hx
        · have hg := h'.trans (Gr.step (st := st') (.cut st'.P st'.B) rfl st'.P st'.B st'.stage
            st'.processed Subset.rfl)
          exact testBlockSt_R es _ (fun s hs => hR s (hg.trans hs))
            (fun s hs => hK s (hg.trans hs)) x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_R es st hR hK
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]
      exact hnext _ (Gr.step (.force e) rfl _ _ _ _ (subset_insert _ _))
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]; exact hnext _ (Gr.step (.absent e) rfl _ _ _ _ Subset.rfl)
    rw [if_neg c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (Gr.step (.absent e) rfl _ _ _ _ Subset.rfl) x hx
    · exact hnext _ (Gr.step (.present e) rfl _ _ _ _ (subset_insert _ _)) x hx

lemma endBlockSt_R {K : State m n → StList m n} (st : State m n) (hR : ∀ s, Gr st s → R s)
    (hK : ∀ s, Gr st s → ∀ x ∈ K s, R x) : ∀ x ∈ endBlockSt k K st, R x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hR _ (Gr.refl _)
  · split_ifs at hx
    · simp at hx
    · exact hK _ (Gr.step (.cut st.P st.B) rfl _ _ _ _ Subset.rfl) x hx

/-- **Every cut state has at most `|P| + 1` stage steps** (MS l. 87). -/
theorem treeSt_stage (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n), stCnt st0.log ≤ st0.P.card →
      ∀ x ∈ treeSt Eset U k family query sat fuel st0, stCnt x.log ≤ x.P.card + 1
  | 0, st0, h => by intro x hx; simp [treeSt] at hx; subst hx; omega
  | fuel+1, st0, h0 => by
    -- states `Gr`-after a state `a` with `#stage(a) ≤ |a.P| + 1`
    have base : ∀ a : State m n, stCnt a.log ≤ a.P.card + 1 → ∀ s, Gr a s →
        stCnt s.log ≤ s.P.card + 1 := fun a ha s hs => by
      have := card_le_card hs.1; rw [hs.2]; omega
    have hb0 : stCnt st0.log ≤ st0.P.card + 1 := by omega
    simp only [treeSt]
    refine starBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) Eset true _ st0 (base st0 hb0) ?_
    intro sA hA
    have hA' : stCnt sA.log ≤ sA.P.card := by
      have := card_le_card hA.1; rw [hA.2]; omega
    refine endBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) k sA (base sA (by omega)) ?_
    intro st hst
    have hst' : stCnt st.log ≤ st.P.card := by
      have := card_le_card hst.1; rw [hst.2]; omega
    intro x hx
    try dsimp only at hx
    revert hx
    cases hc : candidate Eset U st family 0 with
    | none => intro hx; simp at hx; subst hx; omega
    | some q =>
      obtain ⟨i, J⟩ := q
      have hel : Eligible Eset U st J := candidate_eligible Eset U st family 0 (i, J) hc
      intro hx
      try dsimp only at hx
      set stS : State m n := { st with log := .stage i :: st.log } with hstS
      have hS : stCnt stS.log = stCnt st.log + 1 := by
        simp [hstS, stCnt, List.countP_cons, isStageStep]
      have hSb : stCnt stS.log ≤ stS.P.card + 1 := by rw [hS]; exact Nat.succ_le_succ hst'
      refine commitSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) _ stS (fun s1 g1 hcov => ?_) x hx
      refine endBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) k s1 (fun s hs => base stS hSb s (g1.trans hs)) ?_
      intro st1 h1
      have g1' := g1.trans h1
      refine starBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) Eset false _ st1 (fun s hs => base stS hSb s (g1'.trans hs)) ?_
      intro sS hS'
      have g2 := g1'.trans hS'
      refine endBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) k sS (fun s hs => base stS hSb s (g2.trans hs)) ?_
      intro st2 h2
      have g3 := g2.trans h2
      refine testBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) Eset k _ st2 (fun s hs => base stS hSb s (g3.trans hs)) ?_
      intro sT hT
      have g4 := g3.trans hT
      refine endBlockSt_R (fun x : State m n => stCnt x.log ≤ x.P.card + 1) k sT (fun s hs => base stS hSb s (g4.trans hs)) ?_
      intro st3 h3
      have g5 := g4.trans h3
      intro y hy
      try dsimp only at hy
      split_ifs at hy with hdec
      · simp at hy; subst hy; exact base stS hSb _ g5
      · -- the stage did not decide its term: it added an edge
        have hcov3 : ∀ e ∈ covering Eset J, e ∈ st3.P := fun e he =>
          (h1.1.trans (hS'.1.trans (h2.1.trans (hT.1.trans h3.1))))
            (hcov e (mem_toList.mpr he))
        have hlt := progress hel g5.1 hcov3 hdec
        refine treeSt_stage family query sat fuel _ ?_ y hy
        show stCnt st3.log ≤ st3.P.card
        rw [g5.2, hS]
        omega

/-- **`hstage` of `hwords_of_potential`**, along every witness log. -/
theorem hstage_witness {ι : Type} (ks k D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.countP isStageStep ≤ T.card + 1 := by
  intro i ρ T hT
  obtain ⟨-, ⟨p, hp, hsup, hlog⟩, -⟩ :=
    supWit_used_final (n := n) (b := b) ks k D (F i) query sat ⟨ρ, T⟩ hT
  have hPT := (mem_allSupports_iff hsup).2.2
  rw [hlog]
  have := treeSt_stage p.1.1 p.1.2 k (F i ρ) (query ρ) (sat ρ) (k+1) ⟨∅, ∅, 0, [], []⟩
    (by simp [stCnt]) p.2 hp
  have := card_le_card hPT
  simp only [stCnt] at *
  omega

/-- **`hwords` with `Φ = Φex`, `hO` and `hstage` discharged**: only the third seat's `hD` (a
saturation answer frees `≥ δ` exclusion edges) and `hAs` (a stage adds `≤ A`), and the tag-2
rule, remain. -/
theorem hwords_of_sat {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (k ks D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (N₂ L Qw : ℕ)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (Wp : ι → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L Qw)
    (htag : ∀ i ρ T e, (tagRest i ρ T e).1 = 2 →
      e ∈ satEdges (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
    (δ A : ℕ) (hA0 : 0 < A) (hδA : 256 * A ≤ δ)
    (hD : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = true → Φex (F i ρ) (pre ++ [s]) + δ ≤ Φex (F i ρ) pre)
    (hAs : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isStageStep s = true → Φex (F i ρ) (pre ++ [s]) ≤ Φex (F i ρ) pre + A) :
    ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j N₂ L Qw :=
  hwords_of_potential I Ω k ks D F query sat N₂ L Qw bit tagRest Wp htag
    (fun i ρ _ => Φex (F i ρ)) δ A hA0 hδA (fun i ρ _ => phi_nil _) hD hAs
    (hO_witness ks k D F query sat) (hstage_witness ks k D F query sat)

end TheoremP.Mobius.Stage
