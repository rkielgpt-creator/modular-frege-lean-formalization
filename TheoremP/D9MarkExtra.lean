module

public import TheoremP.D9MarkPassE
public import TheoremP.D9Agree
public import TheoremP.D9StepsFict
public import TheoremP.D9FictDec

@[expose] public section

/-!
# The mark lemma with the extras of `ρ′`: completeness (l. 104) and soundness (l. 106)

Prior art checked (23 Dec, 00:15 UTC): `D9MarkPassE.mark_passE` (constant seat) is the core
mark lemma; `D9Agree.passE_pull` (second seat, PR 927) moves `passE` between the full board and
the restricted board for alive terms, for any `seg`; `audits/lean-agree-read.md` (PR 928) asks
for both halves below.  No other seat's file is edited.

The text: MixedSwitching (MS) at 31605cfd.  l. 89: a fictitious partner avoids "both the current
`C(J)` and every earlier processed `C`".  l. 104: completeness of the decoder's test for the true
candidate.  l. 106: spurious passes and their marks.

The decoder sees, on the restricted board (`ρ′ = r.extend (commits ∪ fict)`, so every extra is
`r.edge` of a restricted edge and `passE_pull` applies with `seg ∪ X`), the stage's true
commitments `seg` plus the extras `X = Fc ∪ Fi`: future commitments `Fc` and unidentified
fictitious edges `Fi`.

* **Completeness (l. 104)**, `passE_extras_complete`: if the true candidate `J` passes on
  `seg` and the extras avoid `C(J)`, it passes on `seg ∪ Fc ∪ Fi` (coverage is monotone; the
  bit-zero clause reads `Pst` only).  The fictitious half of the avoidance is proved from the
  slots (`fict_avoid_stage`: every fictitious edge chosen at or after the stage of `J` avoids
  `C(J)`, by the `CState` exclusions `d.2.1 = nbr U w`, `d.2.2 = nbr C w`).
* **Soundness (l. 106)**, `eligible_of_dense`, `mark_extras`: if `J′` passes on
  `seg ∪ Fc ∪ Fi` with `seg, Fc ⊆ E` and is **not** eligible at the stage start, then some dense
  vertex of `J′` has an allowed cover in `Fi` and every allowed cover of it in the decoder's
  dense matching is in `Fi` (so a mark on an unidentified fictitious edge, `WordX`'s tag-0
  `cidx`, is needed): a cover by `E` edges with the bit clause and the diffuse clause of `passE`
  would make `J′` eligible.
* `*_full`: both on the full board through `passE_pull`.

Left as a hypothesis: `Disjoint J.C Fc` (a future commitment cannot hit `C(J)`, because the
stage's test block would have forced it; MS l. 104), a tree fact.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {a c : ℕ}

/-! ## Completeness (l. 104) -/

/-- **Completeness with extras.** -/
theorem passE_extras_complete {Eset U Pst seg X : Finset (E a c)} {J : Term a c}
    (h : passE Eset U Pst seg J) (hX : Disjoint J.C X) : passE Eset U Pst (seg ∪ X) J := by
  refine ⟨fun w hw => ?_, h.2.1, ?_⟩
  · obtain ⟨e, he, h1, h2⟩ := h.1 w hw
    refine ⟨e, ?_, h1, h2⟩
    rcases mem_union.1 he with he | he
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_union_left _ he)
  · have h3 : Disjoint J.C (Pst ∪ seg) := h.2.2
    unfold DiffuseTest
    rw [← union_assoc]
    exact disjoint_union_right.2 ⟨h3, hX⟩

/-! ## Soundness (l. 106) -/

/-- A dense cover by `E` edges, with `passE`'s bit and diffuse clauses, is eligibility. -/
theorem eligible_of_dense {Eset U Pst seg M : Finset (E a c)} {J : Term a c} {st : State a c}
    (hP : st.P = Pst) (hpass : passE Eset U Pst seg J) (hM : M ⊆ Eset)
    (hD : DenseOK J.H J.A M) : Eligible Eset U st J := by
  refine ⟨fun w hw => ?_, fun e he hb => ?_, ?_⟩
  · obtain ⟨e, he, h1, h2⟩ := hD w hw
    exact ⟨e, hM he, h1, h2⟩
  · obtain ⟨heE, w, hw, h1, h2⟩ := mem_filter.1 he
    exact hpass.2.1 e (hP ▸ hb.1) heE hb.2.2 w hw h1 h2
  · rw [hP]
    exact disjoint_of_subset_right subset_union_left hpass.2.2

/-- **Soundness with extras: a spurious pass needs an unidentified fictitious edge.** -/
theorem mark_extras {Eset U Pst seg Fc Fi : Finset (E a c)} {J : Term a c} {st : State a c}
    (hP : st.P = Pst) (hpass : passE Eset U Pst (seg ∪ Fc ∪ Fi) J)
    (hseg : seg ⊆ Eset) (hFc : Fc ⊆ Eset) (hne : ¬ Eligible Eset U st J) :
    ∃ w ∈ J.H, (¬ ∃ e ∈ (Pst ∩ Eset ∩ U) ∪ (seg ∪ Fc), At w e ∧ e ∈ J.A w) ∧
      (∃ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), e ∈ Fi ∧ At w e ∧ e ∈ J.A w) ∧
      ∀ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), At w e → e ∈ J.A w → e ∈ Fi := by
  set M := (Pst ∩ Eset ∩ U) ∪ (seg ∪ Fc) with hMdef
  have hsub : denseD Eset U Pst (seg ∪ Fc ∪ Fi) \ Fi ⊆ M := by
    intro e he
    obtain ⟨he, hf⟩ := mem_sdiff.1 he
    simp only [denseD, mem_union] at he
    rcases he with h | (h | h) | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_union_right _ h)
    · exact absurd h hf
  have hcont : M ⊆ denseD Eset U Pst (seg ∪ Fc ∪ Fi) := by
    intro e he
    simp only [hMdef, denseD, mem_union] at he ⊢
    tauto
  have hME : M ⊆ Eset := by
    intro e he
    rcases mem_union.1 he with h | h
    · exact (mem_inter.1 (mem_inter.1 h).1).2
    · rcases mem_union.1 h with h | h
      · exact hseg h
      · exact hFc h
  have hfail : ¬ DenseOK J.H J.A M := fun hD => hne (eligible_of_dense hP hpass hME hD)
  exact mark_passE hpass hcont hsub hfail

/-! ## The fictitious edges avoid `C(J)` (l. 89) -/

variable {m n : ℕ}

lemma nbr_mono {X Y : Finset (E m n)} (h : X ⊆ Y) (w : Vtx m n) : nbr X w ⊆ nbr Y w := by
  cases w <;> exact image_subset_image fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩

lemma nbr_union (X Y : Finset (E m n)) (w : Vtx m n) :
    nbr (X ∪ Y) w ⊆ nbr X w ∪ nbr Y w := by
  intro v hv
  cases w <;>
  · simp only [nbr, mem_image, mem_filter, mem_univ, true_and, mem_union] at hv ⊢
    obtain ⟨x, hx, rfl⟩ := hv
    rcases hx with hx | hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

lemma mem_nbr_of_pairEdge {X : Finset (E m n)} {w b : Vtx m n} {e : E m n}
    (h : pairEdge w b = some e) (he : e ∈ X) : b ∈ nbr X w := by
  rcases w with v | c' <;> rcases b with v1 | c1 <;> simp [pairEdge] at h <;> subst h <;>
    simp [nbr, he]

/-- Every slot after a point where `X ⊆ U ∪ C` excludes the neighbours of its center in `X`. -/
lemma slots_exclude (family : List (Term m n)) (X : Finset (E m n)) :
    ∀ (l : List (Step m n)) (U C : Finset (E m n)), X ⊆ U ∪ C →
      ∀ k (h1 : k < (slotsAux family l U C).length) (h2 : k < (centersAux l).length),
        nbr X (centersAux l)[k] ⊆ ((slotsAux family l U C)[k]).2.1 ∪
          ((slotsAux family l U C)[k]).2.2
  | [], _, _, _, k, h1, _ => by simp [slotsAux] at h1
  | s :: l, U, C, hX, k, h1, h2 => by
    cases s with
    | stage i =>
      exact slots_exclude family X l (U ∪ C) _ (subset_union_left.trans' hX) k h1 h2
    | star w e =>
      rcases k with _ | k
      · simp only [slotsAux, centersAux, List.getElem_cons_zero]
        exact (nbr_mono hX w).trans (nbr_union U C w)
      · simp only [slotsAux, centersAux, List.getElem_cons_succ]
        exact slots_exclude family X l U C hX k (by simpa [slotsAux] using h1)
          (by simpa [centersAux] using h2)
    | commit _ => exact slots_exclude family X l U C hX k h1 h2
    | sat _ _ => exact slots_exclude family X l U C hX k h1 h2
    | present _ => exact slots_exclude family X l U C hX k h1 h2
    | absent _ => exact slots_exclude family X l U C hX k h1 h2
    | force _ => exact slots_exclude family X l U C hX k h1 h2
    | cut _ _ => exact slots_exclude family X l U C hX k h1 h2

/-- `slotsAux` across a stage step. -/
lemma slotsAux_split (family : List (Term m n)) (i : ℕ) (suf : List (Step m n)) :
    ∀ (pre : List (Step m n)) (U C : Finset (E m n)), ∃ U',
      slotsAux family (pre ++ .stage i :: suf) U C =
        slotsAux family pre U C ++ slotsAux family suf U' ((family[i]?.map (·.C)).getD ∅)
  | [], U, C => ⟨U ∪ C, by simp [slotsAux]⟩
  | s :: pre, U, C => by
    cases s with
    | stage j =>
      obtain ⟨U', h⟩ := slotsAux_split family i suf pre (U ∪ C) ((family[j]?.map (·.C)).getD ∅)
      exact ⟨U', by simp only [List.cons_append, slotsAux]; exact h⟩
    | star w e =>
      obtain ⟨U', h⟩ := slotsAux_split family i suf pre U C
      exact ⟨U', by simp only [List.cons_append, slotsAux, h, List.cons_append]⟩
    | commit _ => exact slotsAux_split family i suf pre U C
    | sat _ _ => exact slotsAux_split family i suf pre U C
    | present _ => exact slotsAux_split family i suf pre U C
    | absent _ => exact slotsAux_split family i suf pre U C
    | force _ => exact slotsAux_split family i suf pre U C
    | cut _ _ => exact slotsAux_split family i suf pre U C

/-- **The fictitious edges chosen at or after the stage of `J` avoid `C(J)`** (MS l. 89):
for the witness path's forward log `pre ++ stage i :: suf`, every label at a position at or
after the stage's first slot gives an edge outside `C(family[i])`. -/
theorem fict_avoid_stage (family : List (Term m n)) (wlog : List (Step m n))
    (used₀ : Finset (Vtx m n)) (pre suf : List (Step m n)) (i : ℕ)
    (hsplit : wlog.reverse = pre ++ .stage i :: suf)
    {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next (s₀ family wlog used₀).slots.length
      (s₀ family wlog used₀))
    (k : ℕ) (hk0 : (centersAux pre).length ≤ k) (hk : k < l.length) (e : E m n)
    (he : pairEdge ((centersAux wlog.reverse)[k]'(by
      have := transcripts_length CState.opts CState.next _ _ l hl
      rw [s₀_slots_length] at this; omega)) (l[k]) = some e) :
    e ∉ (family[i]?.map (·.C)).getD ∅ := by
  intro hX
  set X := (family[i]?.map (·.C)).getD ∅
  have hla := transcripts_length CState.opts CState.next _ _ l hl
  obtain ⟨-, -, hF⟩ := cstate_fresh _ (s₀ family wlog used₀) l hl
  have hL := List.forall₂_iff_get.1 hF
  have hkS : k < ((s₀ family wlog used₀).slots.take
      (s₀ family wlog used₀).slots.length).length := by rw [List.take_length]; omega
  have hb := hL.2 k hkS hk
  simp only [List.get_eq_getElem, List.getElem_take] at hb
  obtain ⟨U', hU'⟩ := slotsAux_split family i suf pre ∅ ∅
  have hsl : (s₀ family wlog used₀).slots = slotsAux family pre ∅ ∅ ++
      slotsAux family suf U' X := by
    show slotsAux family wlog.reverse ∅ ∅ = _
    rw [hsplit, hU']
  have hc : centersAux wlog.reverse = centersAux pre ++ centersAux suf := by
    rw [hsplit, centersAux_append]; rfl
  have hpre := slots_length family pre ∅ ∅
  have hsuf := slots_length family suf U' X
  set k' := k - (centersAux pre).length
  have hk'1 : k' < (slotsAux family suf U' X).length := by
    have h1 : (s₀ family wlog used₀).slots.length = (centersAux wlog.reverse).length :=
      s₀_slots_length _ _ _
    rw [hc, List.length_append] at h1
    omega
  have hk'2 : k' < (centersAux suf).length := by omega
  have hex := slots_exclude family X suf U' X subset_union_right k' hk'1 hk'2
  have hslot : (s₀ family wlog used₀).slots[k]'(by omega) = (slotsAux family suf U' X)[k'] := by
    simp only [hsl]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hcen : (centersAux wlog.reverse)[k]'(by rw [hc, List.length_append]; omega) =
      (centersAux suf)[k'] := by
    simp only [hc]
    rw [List.getElem_append_right (by omega)]
  have hbn := mem_nbr_of_pairEdge he hX
  rw [hcen] at hbn
  have := hex hbn
  rw [← hslot] at this
  rcases mem_union.1 this with h | h
  · exact hb.2.1 h
  · exact hb.2.2 h

/-! ## On the full board, through `passE_pull` -/

variable {M N : ℕ}

/-- **Completeness on the full board.** -/
theorem passEFull_extras_complete (r : Restriction M N m n) {x : Term M N} (hal : Alive r x)
    {Eset U Pst seg X : Finset (E m n)} (h : passEFull r Eset U Pst seg x)
    (hX : Disjoint (Term.pull r x).C X) : passEFull r Eset U Pst (seg ∪ X) x :=
  (passE_pull r x hal _ _ _ _).2
    (passE_extras_complete ((passE_pull r x hal _ _ _ _).1 h) hX)

/-- **Soundness on the full board.** -/
theorem mark_extras_full (r : Restriction M N m n) {x : Term M N} (hal : Alive r x)
    {Eset U Pst seg Fc Fi : Finset (E m n)} {st : State m n} (hP : st.P = Pst)
    (hpass : passEFull r Eset U Pst (seg ∪ Fc ∪ Fi) x) (hseg : seg ⊆ Eset) (hFc : Fc ⊆ Eset)
    (hne : ¬ Eligible Eset U st (Term.pull r x)) :
    ∃ w ∈ (Term.pull r x).H,
      (¬ ∃ e ∈ (Pst ∩ Eset ∩ U) ∪ (seg ∪ Fc), At w e ∧ e ∈ (Term.pull r x).A w) ∧
      (∃ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), e ∈ Fi ∧ At w e ∧ e ∈ (Term.pull r x).A w) ∧
      ∀ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), At w e → e ∈ (Term.pull r x).A w → e ∈ Fi :=
  mark_extras hP ((passE_pull r x hal _ _ _ _).1 hpass) hseg hFc hne

end TheoremP.Mobius.Stage
