module

public import TheoremP.D9MarkExtra

@[expose] public section

/-!
# `ρ′` plus the word identify the stage's term (MS l. 100, l. 104, l. 106)

Prior art checked (23 Dec, 00:30 UTC): `D9Identify.identify` (second seat) ties `firstPass` to
`candidate` for any test; `D9Agree.firstPass_pull_all` (second seat, PR 927/928) moves the scan
between the alive restricted family and the full-board family for `passE`/`passEFull`;
`D9MarkExtra` (constant seat, PR 938) has completeness and the mark lemma.  The toy check of
PR 933 finds that the remaining collisions vanish once the stage term is known; this file proves
that the decoder's marked scan returns that term.  No other seat's file is edited.

* `passM … Mk`: the decoder's test on `ρ′`'s matchings with the marked edges `Mk` removed from
  the dense one: dense on `denseD (seg ∪ Fc ∪ Fi) \ Mk`, the bit clause, diffuse on
  `Pst ∪ (seg ∪ Fc ∪ Fi)` (`Fc` future commitments, `Fi` fictitious edges).
* `markSet`: for a spurious term (not eligible, passes with the extras) the dense edges at one
  dense vertex `w` from `mark_extras` (all of them fictitious); the word records `w` by its
  dense index and the orientation (l. 100).  `marks` is their union over the family; `⊆ Fi`.
* `identify_marked`: if `J` is the stage's candidate, passes on the actual edges, and avoids
  the extras (`Disjoint J.C (Fc ∪ Fi)`: `fict_avoid_stage` and the l. 98 tree fact), and the
  fictitious edges are not actual dense edges, then the marked scan returns `(i, J)`.
* `firstPass_pull_gen`, `identify_marked_full`: the same scan on the **full-board** family
  returns a base term `x ∈ Fb` with `Term.pull r x = J`, at the index whose alive count is `i`.
  Its tests read `r` only through `r.extend` of the decoded sets and `r.edge`, i.e. on `ρ′`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {a c : ℕ}

/-- The decoder's marked test. -/
def passM (Eset U Pst seg Fc Fi Mk : Finset (E a c)) (J : Term a c) : Prop :=
  DenseOK J.H J.A (denseD Eset U Pst (seg ∪ Fc ∪ Fi) \ Mk) ∧
  (∀ e ∈ Pst, e ∈ Eset → e ∉ U → ∀ w ∈ J.H, At w e → e ∉ J.A w) ∧
  DiffuseTest J.C (Pst ∪ (seg ∪ Fc ∪ Fi))

lemma passE_of_passM {Eset U Pst seg Fc Fi Mk : Finset (E a c)} {J : Term a c}
    (h : passM Eset U Pst seg Fc Fi Mk J) : passE Eset U Pst (seg ∪ Fc ∪ Fi) J :=
  ⟨h.1.mono sdiff_subset, h.2.1, h.2.2⟩

/-- **Completeness for the marked test.** -/
lemma passM_true {Eset U Pst seg Fc Fi Mk : Finset (E a c)} {J : Term a c}
    (htrue : passE Eset U Pst seg J) (hX : Disjoint J.C (Fc ∪ Fi))
    (hMk : Disjoint Mk (denseD Eset U Pst seg)) : passM Eset U Pst seg Fc Fi Mk J := by
  refine ⟨htrue.1.mono fun e he => ?_, htrue.2.1, ?_⟩
  · refine mem_sdiff.2 ⟨?_, fun hm => disjoint_left.1 hMk hm he⟩
    unfold denseD at he ⊢
    rcases mem_union.1 he with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ h))
  · have h3 : Disjoint J.C (Pst ∪ seg) := htrue.2.2
    unfold DiffuseTest
    rw [show Pst ∪ (seg ∪ Fc ∪ Fi) = (Pst ∪ seg) ∪ (Fc ∪ Fi) by
      ext; simp only [mem_union]; tauto]
    exact disjoint_union_right.2 ⟨h3, hX⟩

/-- **A marked vertex kills the term.** -/
lemma not_passM_of_mark {Eset U Pst seg Fc Fi Mk : Finset (E a c)} {J : Term a c}
    (hw : ∃ w ∈ J.H, ∀ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), At w e → e ∈ J.A w → e ∈ Mk) :
    ¬ passM Eset U Pst seg Fc Fi Mk J := by
  intro h
  obtain ⟨w, hwH, hall⟩ := hw
  obtain ⟨e, he, h1, h2⟩ := h.1 w hwH
  exact (mem_sdiff.1 he).2 (hall e (mem_sdiff.1 he).1 h1 h2)

/-- **Ruling case 1: an earlier term whose `C` meets the extras fails the diffuse test** (the
diffuse matching is all of `ρ′`, MS l. 92–98), so it needs no mark. -/
lemma not_passM_of_C_meets {Eset U Pst seg Fc Fi Mk : Finset (E a c)} {J : Term a c}
    (h : ¬ Disjoint J.C (Fc ∪ Fi)) : ¬ passM Eset U Pst seg Fc Fi Mk J := by
  intro hp
  apply h
  refine disjoint_of_subset_right (fun e he => ?_) hp.2.2
  rcases mem_union.1 he with h1 | h1
  · exact mem_union_right _ (mem_union_left _ (mem_union_right _ h1))
  · exact mem_union_right _ (mem_union_right _ h1)

/-- **Ruling case 2: otherwise the diffuse test is `passE`'s on the actual edges.** -/
lemma diffuse_actual_of_passM {Eset U Pst seg Fc Fi Mk : Finset (E a c)} {J : Term a c}
    (hp : passM Eset U Pst seg Fc Fi Mk J) : DiffuseTest J.C (Pst ∪ seg) :=
  disjoint_of_subset_right (union_subset_union_right
    (subset_union_left.trans subset_union_left)) hp.2.2

/-- The spurious condition of a term (with the side facts `mark_extras` needs). -/
def Spurious (Eset U Pst seg Fc Fi : Finset (E a c)) (st : State a c) (J : Term a c) : Prop :=
  st.P = Pst ∧ seg ⊆ Eset ∧ Fc ⊆ Eset ∧ ¬ Eligible Eset U st J ∧
    passE Eset U Pst (seg ∪ Fc ∪ Fi) J

lemma spurious_vertex {Eset U Pst seg Fc Fi : Finset (E a c)} {st : State a c} {J : Term a c}
    (h : Spurious Eset U Pst seg Fc Fi st J) :
    ∃ w ∈ J.H, ∀ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), At w e → e ∈ J.A w → e ∈ Fi := by
  obtain ⟨hP, hseg, hFc, hne, hpass⟩ := h
  obtain ⟨w, hw, -, -, hall⟩ := mark_extras hP hpass hseg hFc hne
  exact ⟨w, hw, hall⟩

/-- The marked vertex of a spurious term. -/
def markV (Eset U Pst seg Fc Fi : Finset (E a c)) (st : State a c) (J : Term a c)
    (h : Spurious Eset U Pst seg Fc Fi st J) : Vtx a c :=
  Classical.choose (spurious_vertex h)

/-- The edges removed by the mark of a term: the allowed dense edges at its marked vertex. -/
def markSet (Eset U Pst seg Fc Fi : Finset (E a c)) (st : State a c) (J : Term a c) :
    Finset (E a c) :=
  if h : Spurious Eset U Pst seg Fc Fi st J then
    (denseD Eset U Pst (seg ∪ Fc ∪ Fi)).filter fun e =>
      At (markV Eset U Pst seg Fc Fi st J h) e ∧ e ∈ J.A (markV Eset U Pst seg Fc Fi st J h)
  else ∅

/-- All marks of a family. -/
def marks (Eset U Pst seg Fc Fi : Finset (E a c)) (st : State a c) (L : List (Term a c)) :
    Finset (E a c) :=
  L.toFinset.biUnion (markSet Eset U Pst seg Fc Fi st)

lemma markSet_sub {Eset U Pst seg Fc Fi : Finset (E a c)} {st : State a c} (J : Term a c) :
    markSet Eset U Pst seg Fc Fi st J ⊆ Fi := by
  unfold markSet
  split_ifs with h
  · intro e he
    obtain ⟨he1, h1, h2⟩ := mem_filter.1 he
    exact (Classical.choose_spec (spurious_vertex h)).2 e he1 h1 h2
  · exact empty_subset _

lemma marks_sub {Eset U Pst seg Fc Fi : Finset (E a c)} {st : State a c}
    (L : List (Term a c)) : marks Eset U Pst seg Fc Fi st L ⊆ Fi :=
  biUnion_subset.2 fun J _ => markSet_sub J

lemma spurious_marked {Eset U Pst seg Fc Fi : Finset (E a c)} {st : State a c}
    {L : List (Term a c)} {J : Term a c} (hJ : J ∈ L) (h : Spurious Eset U Pst seg Fc Fi st J) :
    ∃ w ∈ J.H, ∀ e ∈ denseD Eset U Pst (seg ∪ Fc ∪ Fi), At w e → e ∈ J.A w →
      e ∈ marks Eset U Pst seg Fc Fi st L := by
  refine ⟨markV Eset U Pst seg Fc Fi st J h, (Classical.choose_spec (spurious_vertex h)).1,
    fun e he h1 h2 => ?_⟩
  refine mem_biUnion.2 ⟨J, List.mem_toFinset.2 hJ, ?_⟩
  unfold markSet
  rw [dif_pos h]
  exact mem_filter.2 ⟨he, h1, h2⟩

/-- **The marked scan returns the stage's term** (restricted board). -/
theorem identify_marked {Eset U Pst seg Fc Fi : Finset (E a c)} {st : State a c}
    (L : List (Term a c)) (i0 i : ℕ) (J : Term a c)
    (hc : candidate Eset U st L i0 = some (i, J)) (hP : st.P = Pst)
    (hseg : seg ⊆ Eset) (hFc : Fc ⊆ Eset)
    (htrue : passE Eset U Pst seg J) (hX : Disjoint J.C (Fc ∪ Fi))
    (hFi : Disjoint Fi (denseD Eset U Pst seg)) :
    firstPass (passM Eset U Pst seg Fc Fi (marks Eset U Pst seg Fc Fi st L)) L i0 =
      some (i, J) := by
  refine identify Eset U st _ L i0 i J hc
    (passM_true htrue hX (disjoint_of_subset_left (marks_sub L) hFi)) ?_
  intro j _ _ J' hJ' hp
  by_contra hne
  have hmem : J' ∈ L := List.mem_of_getElem? hJ'
  exact not_passM_of_mark (spurious_marked hmem ⟨hP, hseg, hFc, hne, passE_of_passM hp⟩) hp

/-! ## The full board -/

variable {M N m n : ℕ}

/-- The marked test on the full board (`r.extend` of the decoder's sets: `ρ′`). -/
def passMFull (r : Restriction M N m n) (Eset U Pst seg Fc Fi Mk : Finset (E m n))
    (x : Term M N) : Prop :=
  DenseOK x.H x.A (r.extend (denseD Eset U Pst (seg ∪ Fc ∪ Fi) \ Mk)) ∧
  (∀ e ∈ Pst, e ∈ Eset → e ∉ U → ∀ w ∈ x.H, At w (r.edge e) → r.edge e ∉ x.A w) ∧
  Disjoint x.C (r.extend (Pst ∪ (seg ∪ Fc ∪ Fi)))

theorem passM_pull (r : Restriction M N m n) (x : Term M N) (hal : Alive r x)
    (Eset U Pst seg Fc Fi Mk : Finset (E m n)) :
    passMFull r Eset U Pst seg Fc Fi Mk x ↔ passM Eset U Pst seg Fc Fi Mk (Term.pull r x) := by
  unfold passMFull passM DiffuseTest
  rw [denseOK_pull r x hal, diffuse_pull r x hal]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h e he heE heU w hw hat hA
    exact h e he heE heU (r.vertex w) ((mem_pullH r x w).mp hw) ((r.incident e w).mpr hat)
      ((mem_pullA r x _ _).mp hA)
  · intro h e he heE heU w hw hat hA
    have hfr : Free r.fixed w := fun f hf hf' => by
      rcases w with v | c'
      · exact (r.separate hf e).1 (by simp [At] at hat hf'; rw [hf', hat])
      · exact (r.separate hf e).2 (by simp [At] at hat hf'; rw [hf', hat])
    obtain ⟨w', rfl⟩ := r.covers hfr
    exact h e he heE heU w' ((mem_pullH r x _).mpr hw) ((r.incident e w').mp hat)
      ((mem_pullA r x _ _).mpr hA)

/-- **Killed terms fail the marked full-board test** (`killed_not_passFull`'s argument). -/
theorem killed_not_passMFull (r : Restriction M N m n) (x : Term M N) (hk : ¬ Alive r x)
    (Eset U Pst seg Fc Fi Mk : Finset (E m n)) : ¬ passMFull r Eset U Pst seg Fc Fi Mk x := by
  intro h
  unfold Alive at hk
  rw [not_and_or] at hk
  rcases hk with hk | hk
  · push Not at hk
    obtain ⟨w, hw, f, hf, hat, hA⟩ := hk
    exact killed_not_denseFull r x _ ⟨w, hw, f, hf, hat, hA⟩ h.1
  · apply hk
    exact disjoint_comm.1 (Finset.disjoint_of_subset_right subset_union_left h.2.2)

/-- **The scan moves between the alive restricted family and the full board**, for any pair
of tests that agree on alive terms and where killed terms fail (`firstPass_pull_all`'s proof). -/
theorem firstPass_pull_gen (r : Restriction M N m n) (pR : Term m n → Prop)
    (pF : Term M N → Prop) (h1 : ∀ x, Alive r x → (pF x ↔ pR (Term.pull r x)))
    (h2 : ∀ x, ¬ Alive r x → ¬ pF x) :
    ∀ (Fb : List (Term M N)) (i0 i0' : ℕ),
      firstPass pR (aliveFamily r Fb) i0 =
        (firstPassB pF Fb i0').map (fun p =>
          (i0 + ((Fb.take (p.1 - i0')).filter fun x => decide (Alive r x)).length,
            Term.pull r p.2)) := by
  intro Fb
  induction Fb with
  | nil => intro _ _; rfl
  | cons x L ih =>
    intro i0 i0'
    by_cases hal : Alive r x
    · have hpe := h1 x hal
      by_cases hp : pF x
      · simp [aliveFamily, List.filter_cons, hal, firstPass, firstPassB, hp, hpe.1 hp]
      · have hp' : ¬ pR (Term.pull r x) := fun h => hp (hpe.2 h)
        have e1 : firstPass pR (aliveFamily r (x :: L)) i0 =
            firstPass pR (aliveFamily r L) (i0 + 1) := by
          simp [aliveFamily, List.filter_cons, hal, firstPass, hp']
        have e2 : firstPassB pF (x :: L) i0' = firstPassB pF L (i0' + 1) := by
          simp [firstPassB, hp]
        rw [e1, e2, ih (i0+1) (i0'+1)]
        rcases hq : firstPassB pF L (i0' + 1) with _ | ⟨k, y⟩
        · rfl
        · have hk := firstPassB_ge _ L _ _ _ hq
          obtain ⟨d, rfl⟩ : ∃ d, k = i0' + 1 + d := ⟨k - (i0'+1), by omega⟩
          simp only [Option.map_some]
          have : i0' + 1 + d - i0' = d + 1 := by omega
          rw [this, List.take_succ_cons, List.filter_cons, ite_cond_eq_true _ _ (by simpa using hal)]
          simp; omega
    · have hp : ¬ pF x := h2 x hal
      have e1 : aliveFamily r (x :: L) = aliveFamily r L := by
        simp [aliveFamily, List.filter_cons, hal]
      have e2 : firstPassB pF (x :: L) i0' = firstPassB pF L (i0' + 1) := by
        simp [firstPassB, hp]
      rw [e1, e2, ih i0 (i0'+1)]
      rcases hq : firstPassB pF L (i0' + 1) with _ | ⟨k, y⟩
      · rfl
      · have hk := firstPassB_ge _ L _ _ _ hq
        obtain ⟨d, rfl⟩ : ∃ d, k = i0' + 1 + d := ⟨k - (i0'+1), by omega⟩
        simp only [Option.map_some]
        have : i0' + 1 + d - i0' = d + 1 := by omega
        rw [this, List.take_succ_cons, List.filter_cons, ite_cond_eq_false _ _ (by simpa using hal)]
        simp

lemma firstPassB_mem (p : Term M N → Prop) :
    ∀ (L : List (Term M N)) (i0 k : ℕ) (x : Term M N), firstPassB p L i0 = some (k, x) → x ∈ L := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp [firstPassB] at h
  | cons y L ih =>
    intro i0 k x h
    simp only [firstPassB] at h
    split_ifs at h with hp
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ _ _ h)

/-- **`ρ′` plus the word identify the full-board term.** The decoder's marked scan of the base
family `Fb` (tests on `r.extend` of its sets, i.e. on `ρ′`) returns a base term `x ∈ Fb` that
pulls back to the stage's candidate `J`, at a position whose alive count is `i`. -/
theorem identify_marked_full (r : Restriction M N m n) (Fb : List (Term M N))
    {Eset U Pst seg Fc Fi : Finset (E m n)} {st : State m n} (i0 i0' i : ℕ) (J : Term m n)
    (hc : candidate Eset U st (aliveFamily r Fb) i0 = some (i, J)) (hP : st.P = Pst)
    (hseg : seg ⊆ Eset) (hFc : Fc ⊆ Eset)
    (htrue : passE Eset U Pst seg J) (hX : Disjoint J.C (Fc ∪ Fi))
    (hFi : Disjoint Fi (denseD Eset U Pst seg)) :
    ∃ k x, firstPassB (passMFull r Eset U Pst seg Fc Fi
        (marks Eset U Pst seg Fc Fi st (aliveFamily r Fb))) Fb i0' = some (k, x) ∧
      x ∈ Fb ∧ Term.pull r x = J ∧
      i = i0 + ((Fb.take (k - i0')).filter fun x => decide (Alive r x)).length := by
  set Mk := marks Eset U Pst seg Fc Fi st (aliveFamily r Fb)
  have hid := identify_marked (aliveFamily r Fb) i0 i J hc hP hseg hFc htrue hX hFi
  rw [firstPass_pull_gen r _ (passMFull r Eset U Pst seg Fc Fi Mk)
    (fun x hal => passM_pull r x hal _ _ _ _ _ _ _)
    (fun x hk => killed_not_passMFull r x hk _ _ _ _ _ _ _) Fb i0 i0'] at hid
  rcases hq : firstPassB (passMFull r Eset U Pst seg Fc Fi Mk) Fb i0' with _ | ⟨k, x⟩
  · rw [hq] at hid; simp at hid
  · rw [hq] at hid
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hid
    exact ⟨k, x, rfl, firstPassB_mem _ Fb _ _ _ hq, hid.2, hid.1.symm⟩

end TheoremP.Mobius.Stage
