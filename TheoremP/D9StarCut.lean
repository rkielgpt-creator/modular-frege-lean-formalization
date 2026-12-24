module

public import TheoremP.D9TreeOrder
public import TheoremP.D9CutCenters
public import TheoremP.D9SupportFam

@[expose] public section

/-!
# `TreeStars` and "centers ⊆ used₀" at the witness of a support (port item 2)

`treeSt_ind`: any state property closed under the tree's two kinds of step (a step that is
not a class-query answer and does not shrink `P`; an answer `e` at a center `w` free in `P`
with `At w e`) holds at every cut state of `treeSt`.  (The same induction as
`D9CutCenters.treeSt_IC`, with the property abstract.)

`SCut st`: the star answers of `st.log` are pairwise distinct and lie in `st.P`, each is at
its center, and every center is covered by `st.P`.  It holds at every cut state
(`cut_SCut`).  At the witness of a support `T` (`supWit`; `P ⊆ T` by `mem_allSupports_iff`):

* `supWit_treeStars`: **`TreeStars`** (`D9TreeOrder`) holds for the witness log and `T`;
* `supWit_centers_used`: **every center lies in `used₀ = ends T`**;
* `supWit_star_at`: every star answer is at its center (the incidence (F3) needs).

Uses only the tree definitions; no edit to the third seat's files.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n : ℕ}

section Ind
variable (Q : State m n → Prop)
  (hstep : ∀ (st : State m n) (s : Step m n) (P' B' : Finset (E m n)) (g : ℕ)
    (pr : List (Term m n)), Q st → (∀ w e, s ≠ .star w e) → st.P ⊆ P' →
      Q ⟨P', B', g, pr, s :: st.log⟩)
  (hans : ∀ (st : State m n) (w : Vtx m n) (e : E m n) (isSat : Bool), Q st → FreeV st.P w →
    At w e → Q ⟨insert e st.P, st.B, st.stage, st.processed,
      (if isSat then Step.sat w e else Step.star w e) :: st.log⟩)
include hstep hans

/-- Continuations that keep `Q`. -/
def QGood (K : State m n → StList m n) : Prop := ∀ st, Q st → ∀ s ∈ K st, Q s

lemma commitSt_Q {K : State m n → StList m n} (hK : QGood Q K) :
    ∀ (es : List (E m n)) (st : State m n), Q st → ∀ s ∈ commitSt es st K, Q s
  | [], st, h => hK st h
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs
    · exact commitSt_Q hK es st h
    · exact commitSt_Q hK es _ (hstep _ (.commit e) _ _ _ _ h (by intros; simp)
        (subset_insert _ _))

variable (Eset U : Finset (E m n)) (k : ℕ)

lemma starBlockSt_Q (isSat : Bool) {K : State m n → StList m n} (hK : QGood Q K) :
    ∀ (ws : List (Vtx m n)) (st : State m n), Q st →
      ∀ s ∈ starBlockSt Eset isSat ws st K, Q s
  | [], st, h => hK st h
  | w :: ws, st, h => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro s hs
      obtain ⟨e, -, hs⟩ := List.mem_flatMap.mp hs
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · have hans' := hans st w e isSat h hw h1.1
        by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hs
          exact hs ▸ hans'
        · simp only [if_pos h1, if_neg h2] at hs
          exact starBlockSt_Q isSat hK ws _ hans' s hs
      · simp [if_neg h1] at hs
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_Q isSat hK ws st h

lemma testBlockSt_Q {K : State m n → StList m n} (hK : QGood Q K) :
    ∀ (es : List (E m n)) (st : State m n), Q st → ∀ s ∈ testBlockSt Eset k es st K, Q s
  | [], st, h => hK st h
  | e :: es, st, h => by
    have hnext : ∀ st' : State m n, Q st' → ∀ s ∈ (st' :: (if k ≤ st'.P.card then [] else
        testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), Q s := by
      intro st' h' s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h'
      · split_ifs at hs
        · simp at hs
        · exact testBlockSt_Q hK es _ (hstep _ (.cut st'.P st'.B) _ _ _ _ h' (by intros; simp)
            subset_rfl) s hs
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_Q hK es st h
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]
      exact hnext _ (hstep _ (.force e) _ _ _ _ h (by intros; simp) (subset_insert _ _))
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]; exact hnext _ (hstep _ (.absent e) _ _ _ _ h (by intros; simp) subset_rfl)
    rw [if_neg c3]
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hnext _ (hstep _ (.absent e) _ _ _ _ h (by intros; simp) subset_rfl) s hs
    · exact hnext _ (hstep _ (.present e) _ _ _ _ h (by intros; simp) (subset_insert _ _)) s hs

lemma endBlockSt_Q {K : State m n → StList m n} (hK : QGood Q K) :
    QGood Q (endBlockSt k K) := by
  intro st h s hs
  simp only [endBlockSt] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h
  · split_ifs at hs
    · simp at hs
    · exact hK _ (hstep _ (.cut st.P st.B) _ _ _ _ h (by intros; simp) subset_rfl) s hs

/-- **Any property closed under the tree's steps holds at every cut state.** -/
theorem treeSt_ind (hmeta : ∀ (st : State m n) (g : ℕ) (pr : List (Term m n)), Q st →
    Q ⟨st.P, st.B, g, pr, st.log⟩) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n), Q st →
      ∀ s ∈ treeSt Eset U k family query sat fuel st, Q s
  | 0, st, h => by intro s hs; simp [treeSt] at hs; exact hs ▸ h
  | fuel+1, st0, h0 => by
    simp only [treeSt]
    refine starBlockSt_Q Q hstep hans Eset true (endBlockSt_Q Q hstep hans k ?_) _ _ h0
    intro st h s hs
    dsimp only at hs
    revert hs
    cases hc : candidate Eset U st family 0 with
    | none => intro hs; simp at hs; exact hs ▸ h
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hs
      dsimp only at hs
      refine commitSt_Q Q hstep hans (endBlockSt_Q Q hstep hans k ?_) _ _
        (hstep _ (.stage i) _ _ _ _ h (by intros; simp) subset_rfl) s hs
      intro st1 h1 s1 hs1
      refine starBlockSt_Q Q hstep hans Eset false (endBlockSt_Q Q hstep hans k ?_) _ _ h1 s1 hs1
      intro st2 h2 s2 hs2
      refine testBlockSt_Q Q hstep hans Eset k (endBlockSt_Q Q hstep hans k ?_) _ _ h2 s2 hs2
      intro st3 h3 s3 hs3
      dsimp only at hs3
      split_ifs at hs3
      · simp at hs3; exact hs3 ▸ h3
      · exact treeSt_ind hmeta family query sat fuel
          { st3 with stage := st3.stage + 1, processed := J :: st3.processed }
          (hmeta st3 _ _ h3) s3 hs3

end Ind

/-- The star pairs (center, answer) of a step list. -/
def starPairs : List (Step m n) → List (Vtx m n × E m n)
  | [] => []
  | .star w e :: l => (w, e) :: starPairs l
  | _ :: l => starPairs l

lemma logStars_eq : ∀ l : List (Step m n), logStars l = (starPairs l).map Prod.snd
  | [] => rfl
  | s :: l => by cases s <;> simp [logStars, starPairs, logStars_eq l]

lemma centersAux_eq : ∀ l : List (Step m n), centersAux l = (starPairs l).map Prod.fst
  | [] => rfl
  | s :: l => by cases s <;> simp [centersAux, starPairs, centersAux_eq l]

lemma starPairs_cons_ne {s : Step m n} (hs : ∀ w e, s ≠ .star w e) (l : List (Step m n)) :
    starPairs (s :: l) = starPairs l := by
  cases s <;> first | rfl | exact absurd rfl (hs _ _)

/-- The invariant: star answers distinct and in `P`, each at its center. -/
def SCut (st : State m n) : Prop :=
  ((starPairs st.log).map Prod.snd).Nodup ∧ ∀ p ∈ starPairs st.log, p.2 ∈ st.P ∧ At p.1 p.2

lemma SCut_step (st : State m n) (s : Step m n) (P' B' : Finset (E m n)) (g : ℕ)
    (pr : List (Term m n)) (h : SCut st) (hs : ∀ w e, s ≠ .star w e) (hP : st.P ⊆ P') :
    SCut ⟨P', B', g, pr, s :: st.log⟩ := by
  unfold SCut at h ⊢
  simp only [starPairs_cons_ne hs]
  exact ⟨h.1, fun p hp => ⟨hP (h.2 p hp).1, (h.2 p hp).2⟩⟩

lemma SCut_ans (st : State m n) (w : Vtx m n) (e : E m n) (isSat : Bool) (h : SCut st)
    (hw : FreeV st.P w) (hat : At w e) :
    SCut ⟨insert e st.P, st.B, st.stage, st.processed,
      (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ := by
  cases isSat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold SCut at h ⊢
    simp only [starPairs, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun he => ?_, h.1⟩, ⟨mem_insert_self _ _, hat⟩,
      fun p hp => ⟨mem_insert_of_mem (h.2 p hp).1, (h.2 p hp).2⟩⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hw _ (h.2 p hp).1 hat
  · simp only [↓reduceIte]
    exact SCut_step st _ _ _ _ _ h (by intros; simp) (subset_insert _ _)

/-- `SCut` at every cut state of the root. -/
theorem cut_SCut (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {s : State m n} (hs : s ∈ treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩) :
    SCut s :=
  treeSt_ind SCut SCut_step SCut_ans Eset U k (fun _ _ _ h => h) family query sat (k+1) _
    (by simp [SCut, starPairs]) s hs

lemma starPairs_append : ∀ (l l' : List (Step m n)),
    starPairs (l ++ l') = starPairs l ++ starPairs l'
  | [], _ => rfl
  | s :: l, l' => by cases s <;> simp [starPairs, starPairs_append l l']

lemma logStars_reverse (l : List (Step m n)) : logStars l.reverse = (logStars l).reverse := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [logStars_eq, logStars_eq] at ih
    rw [List.reverse_cons, logStars_eq, logStars_eq, starPairs_append, List.map_append, ih]
    cases s <;> simp [starPairs]

variable {b : ℕ}

/-- The cut state chosen by `supWit`, with its properties. -/
lemma supWit_state {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    ∃ st : State (n+b) n, SCut st ∧ st.P ⊆ x.2 ∧ IsMatching x.2 ∧
      supWit ks kt D fam query sat x = ⟨st.log, ends x.2⟩ := by
  have hc := Classical.choose_spec (exists_cut_of_mem hx)
  refine ⟨(Classical.choose (exists_cut_of_mem hx)).2, cut_SCut _ _ _ _ _ _ hc.2.1,
    (mem_allSupports_iff hc.2.2).2.2, (mem_allSupports_iff hc.2.2).1, ?_⟩
  rw [supWit, dif_pos hx]

/-- **`TreeStars` at the witness of a support.** -/
theorem supWit_treeStars {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    TreeStars (supWit ks kt D fam query sat x).log x.2 := by
  obtain ⟨st, hS, hP, -, hw⟩ := supWit_state ks kt D fam query sat x hx
  rw [hw]
  refine ⟨?_, fun e he => ?_⟩
  · rw [logStars_reverse, List.nodup_reverse, logStars_eq]; exact hS.1
  · rw [logStars_reverse, List.mem_reverse, logStars_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hP (hS.2 p hp).1

/-- **Every center of the witness path lies in `used₀ = ends T`.** -/
theorem supWit_centers_used {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    ∀ w ∈ centersAux (supWit ks kt D fam query sat x).log.reverse,
      w ∈ (supWit ks kt D fam query sat x).used₀ := by
  obtain ⟨st, hS, hP, -, hw⟩ := supWit_state ks kt D fam query sat x hx
  rw [hw]
  intro w hwc
  rw [centersAux_reverse, List.mem_reverse, centersAux_eq] at hwc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwc
  obtain ⟨he, hat⟩ := hS.2 p hp
  have heT := hP he
  obtain ⟨w, e⟩ := p
  simp only [ends, mem_union, mem_image]
  rcases w with v | c
  · exact Or.inl ⟨e, heT, by simp only [At] at hat; rw [hat]⟩
  · exact Or.inr ⟨e, heT, by simp only [At] at hat; rw [hat]⟩

/-- **Every star answer of the witness path is at its center.** -/
theorem supWit_star_at {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    ∀ p ∈ starPairs (supWit ks kt D fam query sat x).log, At p.1 p.2 := by
  obtain ⟨st, hS, -, -, hw⟩ := supWit_state ks kt D fam query sat x hx
  rw [hw]
  exact fun p hp => (hS.2 p hp).2

end TheoremP.Mobius.Stage
