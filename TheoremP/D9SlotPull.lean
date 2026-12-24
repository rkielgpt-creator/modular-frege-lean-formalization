module

public import TheoremP.D9TreeFact
public import TheoremP.D9Realize
public import TheoremP.D9Orig

@[expose] public section

/-!
# hsat, first tree-side link (MS l. 70): each slot's `U` and `C` pull back from `𝒰 = padU`

Prior art checked (23 Dec, 01:20 UTC): `slotsAux` (D9TreeSide, third seat) emits
`(opp w, nbr U w, nbr C w)` with `U` the union of the processed `C`s and `C` the current one;
`padU`, `mem_padU` (D9Orig) are the unions of `≤ k+1` of the `Lt i`; `stageFamL`, `netBaseD`,
`d9_phpSD` (D9Realize) use `𝒰 = padU (relab τ.row τ.col ∘ Lt₀) (d9k r)`.  `Rel` (D9TreeFact,
mine) is the block relation.  No count of stage steps along a witness log existed; no other
seat's file is edited.

* `*_rel` block lemmas, **`stages_treeSt`**: a snapshot of `treeSt … fuel st0` has at most
  `fuel` more stage steps than `st0`; **`stages_supWit`**: the witness log of every member of
  `supportFamily … kt …` has `≤ kt + 1` stage steps.
* **`slots_pull`**: if every term's `C` is `ρ.residual (S.biUnion Lt)` with `|S| ≤ 1`, every
  slot of a step list with `≤ k+1` stage steps is `(opp w, nbr (ρ.residual GU) w,
  nbr (ρ.residual GC) w)` with `GU, GC ∈ padU Lt k` (and `GC` a single `Lt j` or `∅`).
* `stageFamL_C`: every term of `stageFamL r (netBaseD G g τ Hb) ρ i` has `C = ∅` or
  `C = ρ.residual (botBase G (mkT G g τ) Hb j).C` for a gate `j`.
* `lightO`, `relab_lightO`: the original-board light sets (pushforward along `τ.row, τ.col`);
  `relab τ.row τ.col (lightO j) = (botBase … j).C`.
* **`slot_pull_phpSD`**: on `d9_phpSD`'s families, with `Lt₀ = lightO`, every slot of every
  witness is the pullback of two members of `padU (relab τ.row τ.col ∘ Lt₀) (d9k r)`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n : ℕ}

/-! ## Stage steps along the tree -/

lemma Rel.count {st s : State m n} (h : Rel st s) :
    s.log.countP isStageStep = st.log.countP isStageStep := by
  obtain ⟨new, e, hn⟩ := h.log
  rw [e, List.countP_append]
  have : new.countP isStageStep = 0 := List.countP_eq_zero.2 fun x hx => by simp [hn x hx]
  omega

section Blocks
variable (Eset U : Finset (E m n)) (k : ℕ) (Φ : State m n → Prop)

lemma commitSt_rel {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n),
      (∀ s, Rel st s → ∀ x ∈ K s, Φ x) → ∀ x ∈ commitSt es st K, Φ x
  | [], st, h => h st (Rel.refl st)
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs
    · exact commitSt_rel es st h
    · exact commitSt_rel es _ fun s hs => h s ((Rel.step (.commit e) rfl _ _ _ _
        (subset_insert _ _) Subset.rfl).trans hs)

lemma starBlockSt_rel (isSat : Bool) {K : State m n → StList m n} :
    ∀ (ws : List (Vtx m n)) (st : State m n), (∀ s, Rel st s → Φ s) →
      (∀ s, Rel st s → ∀ x ∈ K s, Φ x) → ∀ x ∈ starBlockSt Eset isSat ws st K, Φ x
  | [], st, _, hK => hK st (Rel.refl st)
  | w :: ws, st, hS, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      have hs : isStageStep (if isSat then Step.sat w e else Step.star w e) = false := by
        cases isSat <;> rfl
      have hg : Rel st ⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ :=
        Rel.step _ hs _ _ _ _ (subset_insert _ _) Subset.rfl
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hx
          exact hx ▸ hS _ hg
        · simp only [if_pos h1, if_neg h2] at hx
          exact starBlockSt_rel isSat ws _ (fun s hs' => hS s (hg.trans hs'))
            (fun s hs' => hK s (hg.trans hs')) x hx
      · simp [if_neg h1] at hx
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_rel isSat ws st hS hK

lemma testBlockSt_rel {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n), (∀ s, Rel st s → Φ s) →
      (∀ s, Rel st s → ∀ x ∈ K s, Φ x) → ∀ x ∈ testBlockSt Eset k es st K, Φ x
  | [], st, _, hK => hK st (Rel.refl st)
  | e :: es, st, hS, hK => by
    have hnext : ∀ st' : State m n, Rel st st' →
        ∀ x ∈ (st' :: (if k ≤ st'.P.card then [] else
          testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), Φ x := by
      intro st' h' x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hS _ h'
      · split_ifs at hx
        · simp at hx
        · have hg := h'.trans (Rel.step (st := st') (.cut st'.P st'.B) rfl st'.P st'.B st'.stage
            st'.processed Subset.rfl Subset.rfl)
          exact testBlockSt_rel es _ (fun s hs => hS s (hg.trans hs))
            (fun s hs => hK s (hg.trans hs)) x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_rel es st hS hK
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]
      exact hnext _ (Rel.step (.force e) rfl _ _ _ _ (subset_insert _ _) Subset.rfl)
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]
      exact hnext _ (Rel.step (.absent e) rfl _ _ _ _ Subset.rfl (subset_insert _ _))
    rw [if_neg c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (Rel.step (.absent e) rfl _ _ _ _ Subset.rfl (subset_insert _ _)) x hx
    · exact hnext _ (Rel.step (.present e) rfl _ _ _ _ (subset_insert _ _) Subset.rfl) x hx

lemma endBlockSt_rel {K : State m n → StList m n} (st : State m n) (hS : ∀ s, Rel st s → Φ s)
    (hK : ∀ s, Rel st s → ∀ x ∈ K s, Φ x) : ∀ x ∈ endBlockSt k K st, Φ x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hS _ (Rel.refl _)
  · split_ifs at hx
    · simp at hx
    · exact hK _ (Rel.step (.cut st.P st.B) rfl _ _ _ _ Subset.rfl Subset.rfl) x hx

end Blocks

/-- **A snapshot has at most `fuel` more stage steps than the start.** -/
theorem stages_treeSt (Eset U : Finset (E m n)) (k : ℕ) (fam : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n), ∀ x ∈ treeSt Eset U k fam query sat fuel st0,
      x.log.countP isStageStep ≤ st0.log.countP isStageStep + fuel
  | 0, st0 => by intro x hx; simp [treeSt] at hx; subst hx; simp
  | fuel+1, st0 => by
    set N := st0.log.countP isStageStep
    simp only [treeSt]
    refine starBlockSt_rel Eset (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) true _ st0
      (fun s hs => by rw [hs.count]; omega) ?_
    intro sA hA
    refine endBlockSt_rel k (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) sA
      (fun s hs => by rw [hs.count, hA.count]; omega) ?_
    intro st hst x hx
    have hc0 : st.log.countP isStageStep = N := by rw [hst.count, hA.count]
    try dsimp only at hx
    revert hx
    cases candidate Eset U st fam 0 with
    | none => intro hx; simp at hx; subst hx; omega
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hx
      try dsimp only at hx
      set stS : State m n := { st with log := .stage i :: st.log }
      have hcS : stS.log.countP isStageStep = N + 1 := by
        simp [stS, List.countP_cons, isStageStep, hc0]
      refine commitSt_rel (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) _ stS ?_ x hx
      intro s1 g1
      refine endBlockSt_rel k (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) s1
        (fun s hs => by rw [hs.count, g1.count]; omega) ?_
      intro st1 h1
      have g1' := g1.trans h1
      refine starBlockSt_rel Eset (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) false _ st1
        (fun s hs => by rw [hs.count, g1'.count]; omega) ?_
      intro sS hS'
      have g2 := g1'.trans hS'
      refine endBlockSt_rel k (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) sS
        (fun s hs => by rw [hs.count, g2.count]; omega) ?_
      intro st2 h2
      have g3 := g2.trans h2
      refine testBlockSt_rel Eset k (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) _ st2
        (fun s hs => by rw [hs.count, g3.count]; omega) ?_
      intro sT hT
      have g4 := g3.trans hT
      refine endBlockSt_rel k (fun s => s.log.countP isStageStep ≤ N + (fuel+1)) sT
        (fun s hs => by rw [hs.count, g4.count]; omega) ?_
      intro st3 h3
      have g5 := g4.trans h3
      intro y hy
      try dsimp only at hy
      split_ifs at hy
      · simp at hy; subst hy; rw [g5.count]; omega
      · have := stages_treeSt Eset U k fam query sat fuel _ y hy
        simp only at this
        rw [g5.count] at this; omega

variable {b : ℕ}

/-- **A witness log has at most `kt + 1` stage steps.** -/
theorem stages_supWit {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n)) :
    (supWit ks kt D fam query sat x).log.countP isStageStep ≤ kt + 1 := by
  unfold supWit
  split_ifs with h
  · have hc := Classical.choose_spec (exists_cut_of_mem h)
    have := stages_treeSt _ _ kt (fam x.1) (query x.1) (sat x.1) (kt+1) _ _ hc.2.1
    simpa using this
  · simp

/-! ## The slots pull back -/

section Pull
variable {a c : ℕ} {ι : Type} [Fintype ι]

lemma residual_biUnion (ρ : Restriction a c m n) (S : Finset ι) (L : ι → Finset (E a c)) :
    ρ.residual (S.biUnion L) = S.biUnion fun j => ρ.residual (L j) := by
  ext e; simp [Restriction.residual]

/-- **Every slot pulls back from `padU`** (generic form). -/
theorem slots_pull (ρ : Restriction a c m n) (Lt : ι → Finset (E a c)) (fam : List (Term m n))
    (hfam : ∀ J ∈ fam, ∃ S : Finset ι, S.card ≤ 1 ∧ J.C = ρ.residual (S.biUnion Lt)) :
    ∀ (l : List (Step m n)) (U C : Finset (E m n)) (SU SC : Finset ι),
      U = ρ.residual (SU.biUnion Lt) → C = ρ.residual (SC.biUnion Lt) → SC.card ≤ 1 →
      ∀ d ∈ slotsAux fam l U C, ∃ w, ∃ SU' SC' : Finset ι,
        SU'.card + SC'.card ≤ SU.card + SC.card + l.countP isStageStep ∧ SC'.card ≤ 1 ∧
        d = (opp w, nbr (ρ.residual (SU'.biUnion Lt)) w, nbr (ρ.residual (SC'.biUnion Lt)) w)
  | [], _, _, _, _, _, _, _ => by simp [slotsAux]
  | .stage i :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd
    simp only [slotsAux] at hd
    obtain ⟨S', hS1, hS'⟩ : ∃ S' : Finset ι, S'.card ≤ 1 ∧
        (fam[i]?.map (·.C)).getD ∅ = ρ.residual (S'.biUnion Lt) := by
      rcases hJ : fam[i]? with _ | J
      · exact ⟨∅, by simp, by simp [Restriction.residual]⟩
      · simpa using hfam J (List.mem_of_getElem? hJ)
    obtain ⟨w, A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l _ _ (SU ∪ SC) S'
      (by rw [hU, hC, residual_biUnion, residual_biUnion, residual_biUnion]; exact union_biUnion.symm)
      hS' hS1 d hd
    refine ⟨w, A, B, ?_, hB, rfl⟩
    have := card_union_le SU SC
    simp only [List.countP_cons, isStageStep, ite_true] at hc ⊢
    omega
  | .star w e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd
    simp only [slotsAux, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨w, SU, SC, by omega, h1, by rw [hU, hC]⟩
    · obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
      exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .commit e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .sat w e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .present e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .absent e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .force e :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B, hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B, by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩
  | .cut P B :: l, U, C, SU, SC, hU, hC, h1 => by
    intro d hd; simp only [slotsAux] at hd
    obtain ⟨w', A, B', hc, hB, rfl⟩ := slots_pull ρ Lt fam hfam l U C SU SC hU hC h1 d hd
    exact ⟨w', A, B', by simpa [List.countP_cons, isStageStep] using hc, hB, rfl⟩

/-- **The slots of a log with `≤ k+1` stage steps pull back from `padU Lt k`.** -/
theorem slots_padU (ρ : Restriction a c m n) (Lt : ι → Finset (E a c)) (fam : List (Term m n))
    (hfam : ∀ J ∈ fam, ∃ S : Finset ι, S.card ≤ 1 ∧ J.C = ρ.residual (S.biUnion Lt))
    (l : List (Step m n)) (k : ℕ) (hl : l.countP isStageStep ≤ k + 1) :
    ∀ d ∈ slotsAux fam l ∅ ∅, ∃ w, ∃ GU ∈ TheoremP.Light.padU Lt k,
      ∃ GC ∈ TheoremP.Light.padU Lt k, (∃ S : Finset ι, S.card ≤ 1 ∧ GC = S.biUnion Lt) ∧
        d = (opp w, nbr (ρ.residual GU) w, nbr (ρ.residual GC) w) := by
  intro d hd
  obtain ⟨w, SU, SC, hc, h1, rfl⟩ := slots_pull ρ Lt fam hfam l ∅ ∅ ∅ ∅
    (by simp [Restriction.residual]) (by simp [Restriction.residual]) (by simp) d hd
  simp only [card_empty, zero_add] at hc
  exact ⟨w, _, TheoremP.Light.mem_padU Lt k SU (by omega), _,
    TheoremP.Light.mem_padU Lt k SC (by omega), ⟨SC, h1, rfl⟩, rfl⟩

end Pull

/-! ## The families of `d9_phpSD` -/

section Fam
open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
variable {a c : ℕ}

lemma mem_take_or {α : Type} {l : List α} {x : α} {j : ℕ} (h : x ∈ l.take j) : x ∈ l :=
  List.mem_of_mem_take h

lemma getD_mem_or {α : Type} (l : List α) (j : ℕ) (d : α) : l.getD j d ∈ l ∨ l.getD j d = d := by
  by_cases hj : j < l.length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  · exact Or.inr (List.getD_eq_default _ _ (by omega))

/-- Every term of an odd-family slot has the `C` of a base term, or `∅`. -/
lemma oddFN_C (N : ℕ) (Js : List (Term a c)) (q : ℕ) :
    ∀ y ∈ Leaves.oddFN N Js q, y.C = ∅ ∨ ∃ z ∈ Js, y.C = z.C := by
  have hg : ∀ j, (Js.getD j Leaves.termNil).C = ∅ ∨ ∃ z ∈ Js, (Js.getD j Leaves.termNil).C = z.C :=
    fun j => (getD_mem_or Js j Leaves.termNil).elim (fun h => Or.inr ⟨_, h, rfl⟩)
      (fun h => Or.inl (by rw [h]; rfl))
  intro y hy
  unfold Leaves.oddFN at hy
  split_ifs at hy
  · exact Or.inr ⟨y, mem_take_or hy, rfl⟩
  · unfold Leaves.oddKind at hy
    split_ifs at hy
    · rw [List.mem_singleton] at hy; subst hy; exact hg _
    · rcases List.mem_append.1 hy with hy | hy
      · exact Or.inr ⟨y, mem_take_or hy, rfl⟩
      · rw [List.mem_singleton] at hy; subst hy; exact hg _
    · rcases List.mem_append.1 hy with hy | hy
      · exact Or.inr ⟨y, hy, rfl⟩
      · rw [List.mem_singleton] at hy; subst hy; exact hg _
    · rw [List.mem_singleton] at hy; subst hy; exact hg _
    · simp at hy

variable {p d M : ℕ} {σ ι : Type} [LinearOrder ι]

lemma netBaseD_mem (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    ∀ z ∈ netBaseD G g τ Hb j, ∃ j', z = botBase G (mkT G g τ) Hb j' := by
  intro z hz
  unfold netBaseD at hz
  split_ifs at hz
  · simp at hz
  · rw [List.mem_singleton] at hz; exact ⟨j, hz⟩
  · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hz; exact ⟨_, rfl⟩
  · simp at hz

/-- **The terms of `stageFamL r (netBaseD …)`**: `C = ∅` or the pullback of a base term's `C`. -/
theorem stageFamL_C (r : ℕ) (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M))
    (ρ : Restriction (M+b) M (n+b) n) (i : ι × Fin (5 * 2^r + 2)) :
    ∀ J ∈ stageFamL r (netBaseD G g τ Hb) ρ i,
      J.C = ∅ ∨ ∃ j', J.C = ρ.residual (botBase G (mkT G g τ) Hb j').C := by
  intro J hJ
  simp only [stageFamL, aliveFamily, List.mem_map, List.mem_filter] at hJ
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hJ
  rcases oddFN_C _ _ _ y hy with h | ⟨z, hz, h⟩
  · left; simp [Term.pull, h, Restriction.residual]
  · obtain ⟨j', rfl⟩ := netBaseD_mem G g τ Hb i.1 z hz
    exact Or.inr ⟨j', by simp [Term.pull, h]⟩

/-- The original-board light sets: the base terms' `C` pushed forward along `τ`. -/
def lightO (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    Finset (Fin (a+b) × Fin a) :=
  (botBase G (mkT G g τ) Hb j).C.image fun e => (τ.row e.1, τ.col e.2)

lemma relab_lightO (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb j) = (botBase G (mkT G g τ) Hb j).C := by
  ext e
  simp only [TheoremP.Light.mem_relab, lightO, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', h1, h2⟩
    have : e' = e := Prod.ext (τ.row.injective h1) (τ.col.injective h2)
    exact this ▸ he'
  · intro he; exact ⟨e, he, rfl, rfl⟩

/-- **hsat's first tree-side link on `d9_phpSD`'s families** (MS l. 70): with
`Lt₀ = lightO`, every slot of every witness log is `(opp w, nbr (ρ.residual GU) w,
nbr (ρ.residual GC) w)` with `GU, GC ∈ padU (relab τ.row τ.col ∘ Lt₀) kt` (`kt = d9k r` there);
`GC` is a single light set or `∅`. -/
theorem slot_pull_phpSD [Fintype ι] (r : ℕ) (G : Net p σ ι d)
    (g : σ → Bool → NetData.Mark (a+b) a) (τ : Restriction (a+b) a (M+b) M)
    (Hb : ι → Finset (Vtx (M+b) M)) (i : ι × Fin (5 * 2^r + 2)) (ks kt D : ℕ)
    (query : Restriction (M+b) M (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (M+b) M (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (x : Σ _ : Restriction (M+b) M (n+b) n, Finset (E (n+b) n)) :
    ∀ dd ∈ slotsAux (stageFamL r (netBaseD G g τ Hb) x.1 i)
        (supWit ks kt D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat x).log.reverse
        ∅ ∅,
      ∃ w, ∃ GU ∈ TheoremP.Light.padU
          (fun j => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb j)) kt,
        ∃ GC ∈ TheoremP.Light.padU
          (fun j => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb j)) kt,
        (∃ S : Finset ι, S.card ≤ 1 ∧
          GC = S.biUnion fun j => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb j)) ∧
        dd = (opp w, nbr (x.1.residual GU) w, nbr (x.1.residual GC) w) := by
  refine slots_padU x.1 _ _ ?_ _ kt ?_
  · intro J hJ
    rcases stageFamL_C r G g τ Hb x.1 i J hJ with h | ⟨j', h⟩
    · exact ⟨∅, by simp, by simp [h, Restriction.residual]⟩
    · exact ⟨{j'}, by simp, by simp [h, relab_lightO]⟩
  · rw [List.countP_reverse]; exact stages_supWit ks kt D _ query sat x

end Fam

end TheoremP.Mobius.Stage
