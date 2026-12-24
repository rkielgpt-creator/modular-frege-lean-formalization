module

public import TheoremP.D9StageInv
public import TheoremP.D9Policy
public import TheoremP.D9BlockEnc

@[expose] public section

/-!
# `hhalf`: the recorded centers are at least half the selected free population (MS l. 30–36)

Prior art checked (23 Dec, 01:40 UTC): `hhalf` is a named input of `D9BlockEnc.sel_lt` and
`D9BlockEnc.sel_total` (constant seat), and of `D9Classes.prod_choose_le_half` (in the real
form `Σ h ≤ 2 Σ a`).  No file on main proves it.  `D9Policy.classQuery` is the class query (the
free vertices of selected classes); `D9Stage.starBlock` runs the star block on it; `D9Link.clsMS`
reads the original class `clsO` on `ρ`'s free board.  No other seat's file is edited.

The text (MixedSwitching at 31605cfd, l. 30–36): "If `a_i` centers are recorded from each
selected class, their total `a′` is at least half the selected population on the free board."
The reason is the star block: it walks the selected free vertices and queries each one still
free; every answer is one new edge, which uses up at most two of them (its center and the
other endpoint).  So the vertices skipped are at most the number of answers.

* `free_lost`: inserting `e` frees no vertex, and a vertex free before and not after lies on `e`.
* `countFree_insert`: if `w ∉ ws` lies on `e`, inserting `e` uses up at most one vertex of `ws`.
* `starBlock_half`: **every state the star block passes on** has `P ⊇ P₀` and the initially free
  vertices of the list at most twice the number of new answers `|P| − |P₀|` (`a′`).  Discarded
  leaves (answers meeting `B`) are the block's own leaves, so `Q` must hold there.
* `classQuery_sum_le`: the selected free counts `Σ_{i ∈ S} h_i` are at most the query length.
* `classBlock_half`: hence `Σ_{i ∈ S} h_i ≤ 2a′` at every state after the class block.
* `freeCnt_eq`, `selected_iff`: the policy's `h_i` and selection rule on `clsMS` are
  `D9BlockEnc`'s `freeCnt` on the image of the free board and its `Selected`.
* `hhalf_MS`: **`D9BlockEnc`'s `hhalf`** in its exact form, `Σ_{selFin} freeCnt ≤ 2a′`, for the
  class block of `d9_phpSD`'s policy (class map `clsMS`, populations `|popO|`, `c = 2^−12`,
  `C = 2^24`).  It holds for any `ρ`, any term `J` and any state, so in particular for the
  τ-filtered `stageFamL r (netBaseD …)` that `d9_phpSD` uses: the family enters only through
  which `J` the stage picks.

Rank: a closed input (no hypothesis left beyond the tree's own data).  It does not by itself
move P vs NP.

Written by the thread "Check the research companion against the repo" (thread session,
Opus 5.5), P vs NP team (account 3), 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Matching Classical

variable {m n : ℕ}

lemma free_lost {P : Finset (E m n)} {e : E m n} {v : Vtx m n}
    (h1 : FreeV P v) (h2 : ¬ FreeV (insert e P) v) : At v e := by
  by_contra hv
  exact h2 fun f hf => by
    rcases mem_insert.1 hf with rfl | hf
    · exact hv
    · exact h1 f hf

lemma freeV_of_insert {P : Finset (E m n)} {e : E m n} {v : Vtx m n}
    (h : FreeV (insert e P) v) : FreeV P v := fun f hf => h f (mem_insert_of_mem hf)

/-- The vertices on an edge: its row end and its column end. -/
lemma at_iff {v : Vtx m n} {e : E m n} : At v e ↔ v = .inl e.1 ∨ v = .inr e.2 := by
  rcases v with x | y
  · simp [At, eq_comm]
  · simp [At, eq_comm]

/-- **Inserting `e` uses up at most one vertex of `W` not containing `e`'s center `w`.** -/
lemma countFree_insert {P : Finset (E m n)} {e : E m n} {w : Vtx m n} (W : Finset (Vtx m n))
    (hw : w ∉ W) (hwe : At w e) :
    (W.filter (FreeV P)).card ≤ (W.filter (FreeV (insert e P))).card + 1 := by
  have hsub : W.filter (FreeV P) ⊆
      W.filter (FreeV (insert e P)) ∪ (({Sum.inl e.1, Sum.inr e.2} : Finset (Vtx m n)).erase w) := by
    intro v hv
    obtain ⟨hvW, hvP⟩ := mem_filter.1 hv
    by_cases h : FreeV (insert e P) v
    · exact mem_union_left _ (mem_filter.2 ⟨hvW, h⟩)
    · refine mem_union_right _ (mem_erase.2 ⟨fun hvw => hw (hvw ▸ hvW), ?_⟩)
      rcases at_iff.1 (free_lost hvP h) with h' | h' <;> simp [h']
  have hpair : (({Sum.inl e.1, Sum.inr e.2} : Finset (Vtx m n)).erase w).card ≤ 1 := by
    have hmem : w ∈ ({Sum.inl e.1, Sum.inr e.2} : Finset (Vtx m n)) := by
      rcases at_iff.1 hwe with h' | h' <;> simp [h']
    rw [card_erase_of_mem hmem]
    have := card_le_two (a := (Sum.inl e.1 : Vtx m n)) (b := Sum.inr e.2)
    omega
  calc (W.filter (FreeV P)).card
      ≤ (W.filter (FreeV (insert e P)) ∪ (({Sum.inl e.1, Sum.inr e.2} : Finset (Vtx m n)).erase w)).card :=
        card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by omega

variable (Eset : Finset (E m n))

/-- **The star block's half bound.**  Every state `st'` the block passes to its continuation
has `st.P ⊆ st'.P` and `|{w ∈ ws free at st}| ≤ 2 (|st'.P| − |st.P|)`. -/
theorem starBlock_half (isSat : Bool) {Q : Label m n → Prop}
    (hdisc : ∀ s : State m n, Q (.discarded, s)) :
    ∀ (ws : List (Vtx m n)), ws.Nodup → ∀ (st : State m n) (K : State m n → TTree m n (Label m n)),
      (∀ st' : State m n, st.P ⊆ st'.P →
        (ws.toFinset.filter (FreeV st.P)).card ≤ 2 * (st'.P.card - st.P.card) → Leaves Q (K st')) →
      Leaves Q (starBlock Eset isSat ws st K)
  | [], _, st, K, hK => by
    unfold starBlock
    exact hK st subset_rfl (by simp)
  | w :: ws, hnd, st, K, hK => by
    have hw : w ∉ ws := (List.nodup_cons.1 hnd).1
    have hnd' : ws.Nodup := (List.nodup_cons.1 hnd).2
    have hwF : w ∉ ws.toFinset := by simpa using hw
    unfold starBlock
    by_cases hf : FreeV st.P w
    · simp only [hf, ↓reduceIte]
      intro e
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · simp only [h1, not_false_eq_true, and_self, ↓reduceIte]
        by_cases h2 : e ∈ st.B
        · simp only [h2, ↓reduceIte]
          exact hdisc _
        · simp only [h2, ↓reduceIte]
          refine starBlock_half isSat hdisc ws hnd' _ K fun st' hP hc => ?_
          replace hP : insert e st.P ⊆ st'.P := hP
          replace hc : (ws.toFinset.filter (FreeV (insert e st.P))).card ≤
            2 * (st'.P.card - (insert e st.P).card) := hc
          have heP : e ∉ st.P := fun he => hf e he h1.1
          have hc1 : (insert e st.P).card = st.P.card + 1 := card_insert_of_notMem heP
          have hsub : st.P ⊆ st'.P := (subset_insert _ _).trans hP
          have hle : (insert e st.P).card ≤ st'.P.card := card_le_card hP
          refine hK st' hsub ?_
          have hcount := countFree_insert (P := st.P) ws.toFinset hwF h1.1
          have hins : ((w :: ws).toFinset.filter (FreeV st.P)) =
              insert w (ws.toFinset.filter (FreeV st.P)) := by
            rw [List.toFinset_cons, filter_insert, ite_eq_left_iff.2 (fun h => absurd hf h)]
          rw [hins, card_insert_of_notMem (fun h => hwF (mem_filter.1 h).1)]
          omega
      · simp only [h1, ↓reduceIte]
        trivial
    · simp only [hf, ↓reduceIte]
      refine starBlock_half isSat hdisc ws hnd' st K fun st' hP hc => hK st' hP ?_
      rw [List.toFinset_cons, filter_insert, ite_eq_right_iff.2 (fun h => absurd h hf)]
      exact hc

open TheoremP.D9Classes in
/-- The selected free counts are at most the class query's length. -/
theorem classQuery_sum_le {T : Type} (cls : T → Vtx m n → Option ℕ) (pop : T → ℕ → ℝ)
    (c C t : ℝ) (st : State m n) (J : T) (S : Finset ℕ)
    (hS : ∀ i ∈ S, D9Classes.Selected (fun (st : State m n) w => FreeV st.P w) cls pop c C t st J i) :
    ∑ i ∈ S, freeCount (fun (st : State m n) w => FreeV st.P w) cls st J i ≤
      ((classQuery (fun (st : State m n) w => FreeV st.P w) cls pop c C t st J).toFinset.filter
        (FreeV st.P)).card := by
  unfold freeCount
  rw [← card_biUnion]
  · refine card_le_card fun w hw => ?_
    obtain ⟨i, hi, hw⟩ := mem_biUnion.1 hw
    obtain ⟨-, hfw, hcl⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨List.mem_toFinset.2 (mem_classQuery.2 ⟨hfw, i, hcl, hS i hi⟩), hfw⟩
  · intro i _ j _ hij
    refine disjoint_left.2 fun w hi hj => hij ?_
    have h1 := (mem_filter.1 hi).2.2
    have h2 := (mem_filter.1 hj).2.2
    rw [h1] at h2; exact Option.some.inj h2

open TheoremP.D9Classes in
/-- **`Σ_{i ∈ S} h_i ≤ 2a′` after the class block**, for every set `S` of selected classes. -/
theorem classBlock_half {T : Type} (cls : T → Vtx m n → Option ℕ) (pop : T → ℕ → ℝ)
    (c C t : ℝ) (st : State m n) (J : T) {Q : Label m n → Prop}
    (hdisc : ∀ s : State m n, Q (.discarded, s)) (K : State m n → TTree m n (Label m n))
    (hK : ∀ st' : State m n, st.P ⊆ st'.P →
      (∀ S : Finset ℕ,
        (∀ i ∈ S, D9Classes.Selected (fun (st : State m n) w => FreeV st.P w) cls pop c C t st J i) →
        ∑ i ∈ S, freeCount (fun (st : State m n) w => FreeV st.P w) cls st J i ≤
          2 * (st'.P.card - st.P.card)) → Leaves Q (K st')) :
    Leaves Q (starBlock Eset false
      (classQuery (fun (st : State m n) w => FreeV st.P w) cls pop c C t st J) st K) :=
  starBlock_half Eset false hdisc _ (classQuery_nodup _ _ _ _ _ _ _ _) st K
    fun st' hP hc => hK st' hP fun S hS => (classQuery_sum_le cls pop c C t st J S hS).trans hc

/-! ## `D9BlockEnc`'s form on `clsMS` -/

variable {b : ℕ}

/-- The free board of `st`, carried to the original board by `ρ.vertex`. -/
def freeBoardO (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n) : Finset (Vtx (m+b) m) :=
  (univ.filter (FreeV st.P)).map ρ.vertex

/-- **The policy's `h_i` on `clsMS` is `D9BlockEnc.freeCnt` on the image of the free board.** -/
theorem freeCnt_eq {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ)
    (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n) (J : Term (n+b) n) (i : ℕ) :
    freeCnt Jt θ (src ρ J) (freeBoardO ρ st) i =
      TheoremP.D9Classes.freeCount (fun (st : State (n+b) n) w => FreeV st.P w)
        (clsMS Jt src θ ρ) st J i := by
  unfold freeCnt TheoremP.D9Classes.freeCount popO freeBoardO
  rw [← card_map ρ.vertex]
  congr 1
  ext v
  rw [mem_inter, mem_filter, mem_map, mem_map]
  constructor
  · rintro ⟨⟨-, hc⟩, w, hw, rfl⟩
    exact ⟨w, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2, hc⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
    exact ⟨⟨mem_univ _, hw2⟩, w, mem_filter.2 ⟨mem_univ _, hw1⟩, rfl⟩

/-- **The two selection rules agree** (`c = 2^−12`, `C = 2^24`, populations `|popO|`). -/
theorem selected_iff {t P h i : ℕ} :
    Selected t P h i ↔
      ((2:ℝ)^(-12:ℤ) * P / (2^24 * t) < h ∧
        (2:ℝ)^(-12:ℤ) / (2^24 * ((i:ℝ) + 1)^2) < h * (1/2:ℝ)^i) := by
  unfold Selected
  have e : (2:ℝ)^(-(i:ℤ)) = (1/2:ℝ)^i := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [e]

/-- The class query of `d9_phpSD`'s policy on `clsMS`: populations `|popO|`, `c = 2^−12`,
`C = 2^24`. -/
def classQueryMS {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ) (t : ℕ)
    (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n) (J : Term (n+b) n) :
    List (Vtx (n+b) n) :=
  TheoremP.D9Classes.classQuery (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ)
    (fun J i => ((popO Jt θ (src ρ J) i).card : ℝ)) ((2:ℝ)^(-12:ℤ)) (2^24) t st J

/-- **`hhalf` (D9BlockEnc), MS l. 30–36.**  After the class block of the stage on `J` at
`st`, every state `st'` passed on satisfies, with `a′ = |st'.P| − |st.P|` the number of
recorded centers and `F` the free board of `st` on the original board,
`Σ_{i ∈ selFin} freeCnt F i ≤ 2a′`, for every bound `B` on the class indices. -/
theorem hhalf_MS {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ) (t B : ℕ)
    (Eset : Finset (E (n+b) n)) (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n)
    (J : Term (n+b) n) {Q : Label (n+b) n → Prop}
    (hdisc : ∀ s : State (n+b) n, Q (.discarded, s)) (K : State (n+b) n → TTree (n+b) n (Label (n+b) n))
    (hK : ∀ st' : State (n+b) n, st.P ⊆ st'.P →
      ∑ i ∈ selFin Jt θ (src ρ J) (freeBoardO ρ st) t B,
          freeCnt Jt θ (src ρ J) (freeBoardO ρ st) i ≤ 2 * (st'.P.card - st.P.card) →
        Leaves Q (K st')) :
    Leaves Q (starBlock Eset false (classQueryMS Jt src θ t ρ st J) st K) := by
  refine classBlock_half Eset _ _ _ _ _ st J hdisc K fun st' hP hS => hK st' hP ?_
  have hinj : Set.InjOn (fun i : Fin B => (i : ℕ)) (selFin Jt θ (src ρ J) (freeBoardO ρ st) t B) :=
    fun i _ j _ h => Fin.ext h
  rw [← sum_image (f := fun i => freeCnt Jt θ (src ρ J) (freeBoardO ρ st) i) hinj]
  have := hS ((selFin Jt θ (src ρ J) (freeBoardO ρ st) t B).image fun i : Fin B => (i : ℕ)) ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => freeCnt_eq Jt src θ ρ st J i)) this
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have hs := (mem_filter.1 hj).2
    rw [selected_iff, freeCnt_eq] at hs
    unfold TheoremP.D9Classes.Selected
    exact_mod_cast hs

end TheoremP.Mobius.Stage
