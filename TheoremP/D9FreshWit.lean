module

public import TheoremP.D9StarCut

@[expose] public section

/-!
# (F2) and (F3) at the witness of a support; `hlayer` (ii)–(iii) for `supWit` (port item 2)

* `CCut st`: the centers of `st.log` are pairwise distinct and covered by `st.P` (the analogue
  of `D9Centers.CInv` on the cut states of `treeSt`); `cut_CCut` holds at every cut state.
* `f2_of`: (F2) `(centers ++ choices).Nodup` from distinct centers, centers ⊆ `used₀`, and
  `cstate_fresh` (choices distinct and outside `used₀`).
* `f3_ofLog`: (F3) no endpoint of a tag-1 edge is a center or a choice, from `TreeStars`, each
  star answer at its center, `IsMatching T`, `ends T ⊆ used₀`, and `cstate_fresh`.
* `hlayer_supWit`: `hlayer` (ii) and (iii) for `TreeSide.ofLog` read off `supWit`, for every
  support `T` and every choice list, with **no tree-side hypothesis left** (only that the tags
  off the star answers are never `0`, and the length `j`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n : ℕ}

/-- Centers distinct and covered. -/
def CCut (st : State m n) : Prop :=
  ((starPairs st.log).map Prod.fst).Nodup ∧ ∀ p ∈ starPairs st.log, ¬ FreeV st.P p.1

lemma CCut_step (st : State m n) (s : Step m n) (P' B' : Finset (E m n)) (g : ℕ)
    (pr : List (Term m n)) (h : CCut st) (hs : ∀ w e, s ≠ .star w e) (hP : st.P ⊆ P') :
    CCut ⟨P', B', g, pr, s :: st.log⟩ := by
  unfold CCut at h ⊢
  simp only [starPairs_cons_ne hs]
  exact ⟨h.1, fun p hp => not_freeV_mono hP (h.2 p hp)⟩

lemma CCut_ans (st : State m n) (w : Vtx m n) (e : E m n) (isSat : Bool) (h : CCut st)
    (hw : FreeV st.P w) (hat : At w e) :
    CCut ⟨insert e st.P, st.B, st.stage, st.processed,
      (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ := by
  cases isSat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold CCut at h ⊢
    simp only [starPairs, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun hm => ?_, h.1⟩, fun hf => hf e (mem_insert_self _ _) hat,
      fun p hp => not_freeV_mono (subset_insert _ _) (h.2 p hp)⟩
    obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hm
    exact h.2 p hp (hpw ▸ hw)
  · simp only [↓reduceIte]
    exact CCut_step st _ _ _ _ _ h (by intros; simp) (subset_insert _ _)

theorem cut_CCut (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {s : State m n} (hs : s ∈ treeSt Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩) :
    CCut s :=
  treeSt_ind CCut CCut_step CCut_ans Eset U k (fun _ _ _ h => h) family query sat (k+1) _
    (by simp [CCut, starPairs]) s hs

/-- (F2) from distinct centers inside `used₀` and `cstate_fresh`. -/
lemma f2_of (family : List (Term m n)) (log : List (Step m n)) (used : Finset (Vtx m n))
    (a : ℕ) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next a (s₀ family log used))
    (hc : (centersAux log.reverse).Nodup) (hcu : ∀ w ∈ centersAux log.reverse, w ∈ used) :
    (centersAux log.reverse ++ l).Nodup := by
  obtain ⟨hnd, hav, -⟩ := cstate_fresh a _ l hl
  refine List.nodup_append.mpr ⟨hc, hnd, fun w hw x hx => ?_⟩
  rintro rfl
  exact hav w hx (hcu w hw)

variable {b : ℕ}

/-- The centers of the witness path are distinct. -/
theorem supWit_centers_nodup {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    (centersAux (supWit ks kt D fam query sat x).log.reverse).Nodup := by
  have hc := Classical.choose_spec (exists_cut_of_mem hx)
  have hw : supWit ks kt D fam query sat x =
      ⟨(Classical.choose (exists_cut_of_mem hx)).2.log, ends x.2⟩ := by
    rw [supWit, dif_pos hx]
  rw [hw, centersAux_reverse, List.nodup_reverse, centersAux_eq]
  exact (cut_CCut _ _ _ _ _ _ hc.2.1).1

end TheoremP.Mobius.Stage

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage Switch.DNF

variable {m n b : ℕ}

/-- (F3) for the tree side read off the witness logs. -/
theorem f3_ofLog {γ : Type} (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (y : Input γ (n+b) n (Vtx (n+b) n))
    (hy : y.2 ∈ (TreeSide.ofLog fam wlog used bit tagRest).fictSet y.1.1 y.1.2)
    (hT : IsMatching y.1.2) (hst : TreeStars (wlog y.1.1 y.1.2) y.1.2)
    (hat : ∀ p ∈ starPairs (wlog y.1.1 y.1.2), At p.1 p.2)
    (hends : ∀ e ∈ y.1.2, Sum.inl e.1 ∈ used y.1.1 y.1.2 ∧ Sum.inr e.2 ∈ used y.1.1 y.1.2) :
    ∀ e ∈ newCommits (TreeSide.ofLog fam wlog used bit tagRest) y,
      Sum.inl e.1 ∉ centersAux (wlog y.1.1 y.1.2).reverse ++ y.2 ∧
      Sum.inr e.2 ∉ centersAux (wlog y.1.1 y.1.2).reverse ++ y.2 := by
  have f1 := f1_ofLog fam wlog used bit tagRest y hst
  obtain ⟨-, hav, -⟩ := cstate_fresh _ _ y.2 hy
  intro e he
  unfold newCommits at he
  rw [List.mem_filter] at he
  obtain ⟨heo, htag⟩ := he
  have heT := f1.2 e heo
  have hns : e ∉ logStars (wlog y.1.1 y.1.2).reverse := by
    intro hs
    simp [TreeSide.ofLog, TreeSide.ofCState, tagOf, hs] at htag
  -- an edge of `T` at a center is that center's star answer
  have hcent : ∀ w ∈ centersAux (wlog y.1.1 y.1.2).reverse, At w e → False := by
    intro w hw hwe
    rw [centersAux_reverse, List.mem_reverse, centersAux_eq] at hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have hpT : p.2 ∈ y.1.2 := hst.2 p.2 (by
      rw [logStars_reverse, List.mem_reverse, logStars_eq]; exact List.mem_map_of_mem hp)
    have hpa := hat p hp
    have heq : p.2 = e := by
      obtain ⟨w, f⟩ := p
      rcases w with v | c
      · simp only [At] at hpa hwe
        exact Prod.ext (hpa.trans hwe.symm) ((hT f hpT e heT).mp (hpa.trans hwe.symm))
      · simp only [At] at hpa hwe
        exact Prod.ext ((hT f hpT e heT).mpr (hpa.trans hwe.symm)) (hpa.trans hwe.symm)
    apply hns
    rw [logStars_reverse, List.mem_reverse, logStars_eq, ← heq]
    exact List.mem_map_of_mem hp
  obtain ⟨h1, h2⟩ := hends e heT
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hcent _ hm rfl
    · exact hav _ hm h1
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hcent _ hm rfl
    · exact hav _ hm h2

/-- `ends T` covers the endpoints of `T`. -/
lemma ends_mem {a c : ℕ} {T : Finset (E a c)} {e : E a c} (he : e ∈ T) :
    Sum.inl e.1 ∈ ends T ∧ Sum.inr e.2 ∈ ends T := by
  simp only [ends, mem_union, mem_image]
  exact ⟨Or.inl ⟨e, he, rfl⟩, Or.inr ⟨e, he, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`hlayer` (ii) and (iii) at the witness of a support**, no tree-side hypothesis left. -/
theorem hlayer_supWit {j N₂ L ks kt D : ℕ}
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (Wp : WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hx : y.1.2 ∈ supportFamily n b ks kt D (fam y.1.1) (query y.1.1) (sat y.1.1))
    (hrest : ∀ e, (tagRest y.1.1 y.1.2 e).1 ≠ 0) :
    let wlog := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log
    let used := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀
    let S := TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest
    let Dt := EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) (mkWord S Wp)
    y.2 ∈ S.fictSet y.1.1 y.1.2 → (S.order y.1.1 y.1.2).length = j →
    (s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length =
        wordA (enc Dt S y).2 ∧
      (enc Dt S y).1 ∈ layer (m+b) m (m - n + wordα (enc Dt S y).2) := by
  intro wlog used S Dt hy hj
  have hx' : (⟨y.1.1, y.1.2⟩ : Σ _ : _, Finset (E (n+b) n)).2 ∈
      supportFamily n b ks kt D (fam y.1.1) (query y.1.1) (sat y.1.1) := hx
  obtain ⟨st, -, -, hT, hw⟩ := supWit_state ks kt D fam query sat ⟨y.1.1, y.1.2⟩ hx'
  have hused : used y.1.1 y.1.2 = ends y.1.2 := by
    show (supWit ks kt D fam query sat ⟨y.1.1, y.1.2⟩).used₀ = _
    rw [hw]
  have hst := supWit_treeStars ks kt D fam query sat ⟨y.1.1, y.1.2⟩ hx'
  have hat := supWit_star_at ks kt D fam query sat ⟨y.1.1, y.1.2⟩ hx'
  have hy' : y.2 ∈ transcripts CState.opts CState.next
      (s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length
      (s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)) := hy
  have hnd := f2_of (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2) _ hy'
    (supWit_centers_nodup ks kt D fam query sat ⟨y.1.1, y.1.2⟩ hx')
    (supWit_centers_used ks kt D fam query sat ⟨y.1.1, y.1.2⟩ hx')
  have hcross := f3_ofLog (fun ρ _ => fam ρ) wlog used bit tagRest y hy hT hst hat
    (fun e he => hused ▸ ends_mem he)
  exact hlayer_ofLog (fun ρ _ => fam ρ) wlog used bit tagRest Wp y hy hj hrest hT hst hnd hcross

end TheoremP.Mobius.Deferred
