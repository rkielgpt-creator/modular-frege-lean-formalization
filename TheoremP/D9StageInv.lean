module

public import TheoremP.D9Stage

@[expose] public section

/-!
# Invariants of the stage tree (for the decoder and the saturation count)

Lemmas about `Mobius.Stage.tree` (`D9Stage.lean`, companion-reader seat, at its head 06f47f2;
that file is not edited).  Leaves carry the path state, so the statements are about all leaf
labels of a tree (`Leaves Q t`).

* `Ext Eset LB st st'`: `st'` extends `st`: `P` and `B` only grow, `B` by edges of `LB`,
  `P ∪ E` stays a matching, the log only grows.  `Ext.trans`, `Ext.stepP`, `Ext.stepB`.
* `matching_insert`: adding an edge that does not conflict keeps a matching.
* Block lemmas, each of the form "if `Q` holds at the leaves the continuation produces from
  every state the block can hand over, and at the block's own leaves, then `Q` holds at all
  leaves of the block": `commit_leaves` (`B` unchanged, committed edges end in `P`),
  `starBlock_leaves` (`B` unchanged), `testBlock_leaves` (`B` grows only by tested edges),
  `endBlock_leaves` (the continuation only sees `|P| < k`).
* `test_B_card`: **a test block adds at most `|C(J)|` edges to `B`**.
* `covered_card_le`, `removed_le`: the vertices covered by `P` on one side number at most
  `|P|`, hence at most `3N/64` when `|P| < k` and `64 k ≤ 3 N`.
* `later_free`, `later_in_list`: the tree-supplied hypotheses of D5's residual lists.
* `candidate_eligible`, `progress`: **a stage that does not decide its term adds an edge to
  `P`**.
* `tree_leaves`: by induction on fuel, every leaf of `tree fuel st0` has a state extending
  `st0`, and no leaf is `exhausted` when `|P| + fuel ≥ k`.
* `root_leaves` (**H5**): no leaf of `root` is `exhausted`, and `P ∪ E` is a matching at every
  leaf when `E` is.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Matching Classical

variable {m n : ℕ}

/-- Adding a non-conflicting edge keeps a matching. -/
lemma matching_insert {M : Finset (E m n)} (hM : IsMatching M) {e : E m n}
    (he : ¬ Conflicts e M) : IsMatching (insert e M) := by
  have key : ∀ f ∈ M, f ≠ e → f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
    intro f hf hne
    constructor
    · intro h
      exact he ⟨f, hf, hne, .inl e.1, rfl, h⟩
    · intro h
      exact he ⟨f, hf, hne, .inr e.2, rfl, h⟩
  intro a ha b hb
  by_cases hab : a = b
  · subst hab; exact ⟨fun _ => rfl, fun _ => rfl⟩
  by_cases hae : a = e
  · have hbM : b ∈ M := by
      rcases mem_insert.mp hb with h | h
      · exact absurd (hae.trans h.symm) hab
      · exact h
    obtain ⟨h1, h2⟩ := key b hbM (fun h => hab (hae.trans h.symm))
    rw [hae]
    exact ⟨fun h => absurd h.symm h1, fun h => absurd h.symm h2⟩
  · have haM : a ∈ M := (mem_insert.mp ha).resolve_left hae
    by_cases hbe : b = e
    · obtain ⟨h1, h2⟩ := key a haM hae
      rw [hbe]
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · exact hM a haM b ((mem_insert.mp hb).resolve_left hbe)

/-- `st'` extends `st`: `P` and `B` only grow, `B` by edges of `LB`, `P ∪ E` stays a
matching, and the log only grows. -/
structure Ext (Eset LB : Finset (E m n)) (st st' : State m n) : Prop where
  P_mono : st.P ⊆ st'.P
  B_mono : st.B ⊆ st'.B
  B_le : st'.B ⊆ st.B ∪ LB
  matching : IsMatching (st.P ∪ Eset) → IsMatching (st'.P ∪ Eset)
  log : ∃ l, st'.log = l ++ st.log

lemma Ext.of_eq {Eset LB : Finset (E m n)} {st st' : State m n} (hP : st'.P = st.P)
    (hB : st'.B = st.B) (hl : ∃ l, st'.log = l ++ st.log) : Ext Eset LB st st' :=
  ⟨hP ▸ Subset.rfl, hB ▸ Subset.rfl, hB ▸ subset_union_left, fun h => hP ▸ h, hl⟩

lemma Ext.refl (Eset LB : Finset (E m n)) (st : State m n) : Ext Eset LB st st :=
  Ext.of_eq rfl rfl ⟨[], rfl⟩

lemma Ext.trans {Eset LB LB' LB'' : Finset (E m n)} {st st' st'' : State m n}
    (h : Ext Eset LB st st') (h' : Ext Eset LB' st' st'') (h1 : LB ⊆ LB'') (h2 : LB' ⊆ LB'') :
    Ext Eset LB'' st st'' := by
  refine ⟨h.P_mono.trans h'.P_mono, h.B_mono.trans h'.B_mono, fun x hx => ?_,
    fun hM => h'.matching (h.matching hM), ?_⟩
  · rcases mem_union.mp (h'.B_le hx) with hx | hx
    · rcases mem_union.mp (h.B_le hx) with hx | hx
      · exact mem_union_left _ hx
      · exact mem_union_right _ (h1 hx)
    · exact mem_union_right _ (h2 hx)
  · obtain ⟨l, hl⟩ := h.log
    obtain ⟨l', hl'⟩ := h'.log
    exact ⟨l' ++ l, by rw [hl', hl, List.append_assoc]⟩

/-- One step: an edge joins `P`. -/
lemma Ext.stepP {Eset LB : Finset (E m n)} {st st' : State m n} {e : E m n}
    (hP : st'.P = insert e st.P) (hB : st'.B = st.B) (hl : ∃ l, st'.log = l ++ st.log)
    (hm : IsMatching (st.P ∪ Eset) → IsMatching (insert e st.P ∪ Eset)) :
    Ext Eset LB st st' :=
  ⟨hP ▸ subset_insert _ _, hB ▸ Subset.rfl, hB ▸ subset_union_left, fun h => hP ▸ hm h, hl⟩

/-- One step: an edge of `LB` joins `B`. -/
lemma Ext.stepB {Eset LB : Finset (E m n)} {st st' : State m n} {e : E m n} (he : e ∈ LB)
    (hP : st'.P = st.P) (hB : st'.B = insert e st.B) (hl : ∃ l, st'.log = l ++ st.log) :
    Ext Eset LB st st' := by
  refine ⟨hP ▸ Subset.rfl, hB ▸ subset_insert _ _, fun x hx => ?_, fun h => hP ▸ h, hl⟩
  rw [hB] at hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_union_right _ he
  · exact mem_union_left _ hx

lemma matching_of_mem {Eset P : Finset (E m n)} {e : E m n} (he : e ∈ Eset)
    (hM : IsMatching (P ∪ Eset)) : IsMatching (insert e P ∪ Eset) := by
  have : insert e P ∪ Eset = P ∪ Eset := by
    rw [insert_union]
    exact insert_eq_of_mem (mem_union_right _ he)
  rw [this]; exact hM

lemma matching_of_free {Eset P : Finset (E m n)} {e : E m n} (he : ¬ Conflicts e (P ∪ Eset))
    (hM : IsMatching (P ∪ Eset)) : IsMatching (insert e P ∪ Eset) := by
  rw [insert_union]
  exact matching_insert hM he

/-- A property of all leaf labels of a tree. -/
def Leaves (Q : Label m n → Prop) : TTree m n (Label m n) → Prop
  | .leaf x => Q x
  | .dead => True
  | .test _ s t => Leaves Q s ∧ Leaves Q t
  | .star _ f => ∀ e, Leaves Q (f e)
  | .force _ t => Leaves Q t
  | .absent _ t => Leaves Q t
  | .cut t => Leaves Q t

lemma Leaves.mono {Q Q' : Label m n → Prop} (h : ∀ x, Q x → Q' x) :
    ∀ t : TTree m n (Label m n), Leaves Q t → Leaves Q' t
  | .leaf x, ht => h x ht
  | .dead, _ => trivial
  | .test _ s t, ht => ⟨Leaves.mono h s ht.1, Leaves.mono h t ht.2⟩
  | .star _ f, ht => fun e => Leaves.mono h (f e) (ht e)
  | .force _ t, ht => Leaves.mono h t ht
  | .absent _ t, ht => Leaves.mono h t ht
  | .cut t, ht => Leaves.mono h t ht

variable {Q : Label m n → Prop} (Eset : Finset (E m n))

lemma toFinset_cons_sub (e : E m n) (es : List (E m n)) :
    es.toFinset ⊆ (e :: es).toFinset := by
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact List.mem_cons_of_mem _ hx

/-- **Commitment block.**  `B` is unchanged and the committed edges are in `P` afterwards. -/
theorem commit_leaves (es : List (E m n)) (hes : ∀ e ∈ es, e ∈ Eset) :
    ∀ (st : State m n) (K : State m n → TTree m n (Label m n)),
      (∀ st', Ext Eset ∅ st st' → (∀ e ∈ es, e ∈ st'.P) → Leaves Q (K st')) →
      Leaves Q (commit es st K) := by
  induction es with
  | nil => intro st K hK; exact hK st (Ext.refl _ _ _) (by simp)
  | cons e es ih =>
    intro st K hK
    have hes' : ∀ x ∈ es, x ∈ Eset := fun x hx => hes x (List.mem_cons_of_mem _ hx)
    unfold commit
    split_ifs with h
    · refine ih hes' st K fun st' h' hin => hK st' h' fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h'.P_mono h
      · exact hin x hx
    · refine ih hes' _ K fun st' h' hin => hK st' ?_ fun x hx => ?_
      · have hstep : Ext Eset ∅ st
            { st with P := insert e st.P, log := .commit e :: st.log } :=
          Ext.stepP rfl rfl ⟨[_], rfl⟩ (matching_of_mem (hes e List.mem_cons_self))
        exact hstep.trans h' Subset.rfl Subset.rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h'.P_mono (mem_insert_self _ _)
        · exact hin x hx

/-- **Star block.**  `B` is unchanged. -/
theorem starBlock_leaves (isSat : Bool) (ws : List (Vtx m n)) :
    ∀ (st : State m n) (K : State m n → TTree m n (Label m n)),
      (∀ st', Ext Eset ∅ st st' → Q (.discarded, st')) →
      (∀ st', Ext Eset ∅ st st' → Leaves Q (K st')) →
      Leaves Q (starBlock Eset isSat ws st K) := by
  induction ws with
  | nil => intro st K _ hK; exact hK st (Ext.refl _ _ _)
  | cons w ws ih =>
    intro st K hd hK
    unfold starBlock
    by_cases h : FreeV st.P w
    · simp only [h, ↓reduceIte]
      intro e
      have hstep : ∀ s : Step m n, ¬ Conflicts e (st.P ∪ Eset) → Ext Eset ∅ st
          { st with P := insert e st.P, log := s :: st.log } :=
        fun s he => Ext.stepP rfl rfl ⟨[_], rfl⟩ (matching_of_free he)
      dsimp only
      generalize (if isSat = true then Step.sat w e else Step.star w e) = s
      split_ifs with he hb
      · exact hd _ (hstep s he.2)
      · exact ih _ K (fun st' h' => hd st' ((hstep s he.2).trans h' Subset.rfl Subset.rfl))
          (fun st' h' => hK st' ((hstep s he.2).trans h' Subset.rfl Subset.rfl))
      · trivial
    · simp only [h, ↓reduceIte]
      exact ih st K hd hK

/-- **Test block.**  `B` grows only by tested edges. -/
theorem testBlock_leaves (k : ℕ) (es : List (E m n)) :
    ∀ (st : State m n) (K : State m n → TTree m n (Label m n)),
      (∀ st', Ext Eset es.toFinset st st' → Q (.cutoff, st')) →
      (∀ st', Ext Eset es.toFinset st st' → Leaves Q (K st')) →
      Leaves Q (testBlock Eset k es st K) := by
  induction es with
  | nil => intro st K _ hK; exact hK st (Ext.refl _ _ _)
  | cons e es ih =>
    intro st K hc hK
    have hmem : e ∈ (e :: es).toFinset := List.mem_toFinset.mpr List.mem_cons_self
    have hsub := toFinset_cons_sub e es
    -- what happens after one test, from a state `st'` one step after `st`
    have hnext : ∀ st' : State m n, Ext Eset (e :: es).toFinset st st' →
        Leaves Q (.cut (if k ≤ st'.P.card
          then .leaf (.cutoff, { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' hst'
      have hlog : Ext Eset (e :: es).toFinset st
          { st' with log := .cut st'.P st'.B :: st'.log } :=
        hst'.trans (Ext.of_eq (LB := ∅) rfl rfl ⟨[_], rfl⟩) Subset.rfl (empty_subset _)
      show Leaves Q (if k ≤ st'.P.card then _ else _)
      split_ifs with hk
      · exact hc _ hlog
      · exact ih _ K (fun s hs => hc s (hlog.trans hs Subset.rfl hsub))
          (fun s hs => hK s (hlog.trans hs Subset.rfl hsub))
    have hP : ∀ (s : Step m n), (IsMatching (st.P ∪ Eset) → IsMatching (insert e st.P ∪ Eset)) →
        Ext Eset (e :: es).toFinset st { st with P := insert e st.P, log := s :: st.log } :=
      fun s hm => Ext.stepP rfl rfl ⟨[_], rfl⟩ hm
    have hB : ∀ (s : Step m n),
        Ext Eset (e :: es).toFinset st { st with B := insert e st.B, log := s :: st.log } :=
      fun s => Ext.stepB hmem rfl rfl ⟨[_], rfl⟩
    unfold testBlock
    dsimp only
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [h1, ↓reduceIte]
      exact ih st K (fun s hs => hc s ((Ext.refl _ _ st).trans hs hsub hsub))
        (fun s hs => hK s ((Ext.refl _ _ st).trans hs hsub hsub))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e ∈ Eset
      · simp only [h2, ↓reduceIte]
        exact hnext _ (hP _ (matching_of_mem h2))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : Conflicts e (st.P ∪ Eset)
        · simp only [h3, ↓reduceIte]
          exact hnext _ (hB _)
        · simp only [h3, ↓reduceIte]
          exact ⟨hnext _ (hB _), hnext _ (hP _ (matching_of_free h3))⟩

/-- **End of a block.**  The continuation only sees states with `|P| < k`. -/
theorem endBlock_leaves (k : ℕ) (K : State m n → TTree m n (Label m n)) (st : State m n)
    (hc : ∀ st', Ext Eset ∅ st st' → Q (.cutoff, st'))
    (hK : ∀ st', Ext Eset ∅ st st' → st'.P = st.P → st.P.card < k → Leaves Q (K st')) :
    Leaves Q (endBlock k K st) := by
  have hlog : Ext Eset ∅ st { st with log := .cut st.P st.B :: st.log } :=
    Ext.of_eq rfl rfl ⟨[_], rfl⟩
  unfold endBlock
  show Leaves Q (if k ≤ st.P.card then _ else _)
  split_ifs with h
  · exact hc _ hlog
  · exact hK _ hlog rfl (not_le.mp h)

/-- **A test block adds at most `|C|` edges to `B`.** -/
theorem test_B_card {C : Finset (E m n)} {st st' : State m n}
    (h : Ext Eset C.toList.toFinset st st') : st'.B.card ≤ st.B.card + C.card := by
  have := (card_le_card h.B_le).trans (card_union_le _ _)
  rwa [toList_toFinset] at this

/-- The columns covered by `P`. -/
def coveredCols (P : Finset (E m n)) : Finset (Fin n) := P.image Prod.snd

/-- The rows covered by `P`. -/
def coveredRows (P : Finset (E m n)) : Finset (Fin m) := P.image Prod.fst

lemma covered_card_le (P : Finset (E m n)) :
    (coveredCols P).card ≤ P.card ∧ (coveredRows P).card ≤ P.card :=
  ⟨card_image_le, card_image_le⟩

lemma freeV_iff_not_covered (P : Finset (E m n)) (c : Fin n) :
    FreeV P (.inr c) ↔ c ∉ coveredCols P := by
  unfold FreeV coveredCols
  rw [mem_image]
  constructor
  · rintro h ⟨e, he, rfl⟩
    exact h e he rfl
  · intro h e he hat
    exact h ⟨e, he, hat⟩

/-- **The removed vertices number at most `3n/64`** at a state handed over by `endBlock`. -/
theorem removed_le {P : Finset (E m n)} {k : ℕ} {N : ℝ} (hP : P.card < k)
    (hk : 64*(k:ℝ) ≤ 3*N) :
    ((coveredCols P).card : ℝ) ≤ 3*N/64 ∧ ((coveredRows P).card : ℝ) ≤ 3*N/64 := by
  have h1 : ((coveredCols P).card : ℝ) ≤ k := by
    exact_mod_cast (covered_card_le P).1.trans hP.le
  have h2 : ((coveredRows P).card : ℝ) ≤ k := by
    exact_mod_cast (covered_card_le P).2.trans hP.le
  constructor <;> linarith

/-- **D5, tree-supplied hypothesis.**  An edge inserted later has both endpoints free in the
earlier `P`, when the later `P` is a matching. -/
theorem later_free {P P' : Finset (E m n)} (hsub : P ⊆ P') (hM : IsMatching P') {e : E m n}
    (he : e ∈ P') (hne : e ∉ P) : FreeV P (.inl e.1) ∧ FreeV P (.inr e.2) := by
  constructor
  · intro f hf hat
    have h1 : f.1 = e.1 := hat
    have : f = e := Prod.ext h1 ((hM f (hsub hf) e he).mp h1)
    exact hne (this ▸ hf)
  · intro f hf hat
    have h2 : f.2 = e.2 := hat
    have : f = e := Prod.ext ((hM f (hsub hf) e he).mpr h2) h2
    exact hne (this ▸ hf)

/-- **D5, residual edges.**  Every edge of `C` inserted after the state with matching `P` is
in the list of edges of `C` with both endpoints free in `P`. -/
theorem later_in_list {P P' C : Finset (E m n)} (hsub : P ⊆ P') (hM : IsMatching P')
    {e : E m n} (heC : e ∈ C) (he : e ∈ P') (hne : e ∉ P) :
    e ∈ C.filter fun e => FreeV P (.inl e.1) ∧ FreeV P (.inr e.2) :=
  mem_filter.mpr ⟨heC, later_free hsub hM he hne⟩

/-- Along an extension, `P` of the later state is a matching when `P ∪ E` was one. -/
theorem Ext.P_matching {Eset LB : Finset (E m n)} {st st' : State m n}
    (h : Ext Eset LB st st') (hM : IsMatching (st.P ∪ Eset)) : IsMatching st'.P :=
  IsMatching.mono subset_union_left (h.matching hM)

/-! ## The whole tree -/

lemma candidate_eligible (Eset U : Finset (E m n)) (st : State m n) :
    ∀ (fam : List (Term m n)) (i : ℕ) (r : ℕ × Term m n),
      candidate Eset U st fam i = some r → Eligible Eset U st r.2
  | [], _, _, h => by simp [candidate] at h
  | J :: Js, i, r, h => by
    unfold candidate at h
    by_cases hJ : Eligible Eset U st J
    · simp only [hJ, ↓reduceIte, Option.some.injEq] at h
      rw [← h]; exact hJ
    · simp only [hJ, ↓reduceIte] at h
      exact candidate_eligible Eset U st Js (i+1) r h

/-- **A stage that does not decide its term adds an edge to `P`.** -/
lemma progress {Eset U : Finset (E m n)} {st st3 : State m n} {J : Term m n}
    (hel : Eligible Eset U st J) (hsub : st.P ⊆ st3.P)
    (hcov : ∀ e ∈ covering Eset J, e ∈ st3.P) (hnd : ¬ Decided Eset U st3 J) :
    st.P.card < st3.P.card := by
  refine card_lt_card (ssubset_of_subset_of_ne hsub fun hP => hnd ?_)
  have hel3 : Eligible Eset U st3 J := by
    refine ⟨hel.1, fun e he hb => hel.2.1 e he ?_, ?_⟩
    · exact ⟨hP ▸ hb.1, hb.2⟩
    · rw [← hP]; exact hel.2.2
  refine ⟨hel3, fun w hw => ?_⟩
  obtain ⟨e, heE, hat, hA⟩ := hel.1 w hw
  have hc : e ∈ covering Eset J := mem_filter.mpr ⟨heE, w, hw, hat, hA⟩
  have heP := hcov e hc
  by_cases heU : e ∈ U
  · exact ⟨e, mem_inter.mpr ⟨heP, heU⟩, hat, hA⟩
  · exact absurd ⟨heP, heE, heU⟩ (hel3.2.1 e hc)

lemma Ext.up {Eset LB : Finset (E m n)} {st0 a b : State m n} (h : Ext Eset univ st0 a)
    (h' : Ext Eset LB a b) : Ext Eset univ st0 b :=
  h.trans h' Subset.rfl (subset_univ _)

/-- **Every leaf of the stage tree extends the starting state, and no leaf is `exhausted`
when `|P| + fuel ≥ k`.** -/
theorem tree_leaves (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n),
      Leaves (fun x => Ext Eset univ st0 x.2 ∧ (k ≤ st0.P.card + fuel → x.1 ≠ .exhausted))
        (tree Eset U k family query sat fuel st0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st0
    unfold tree
    refine ⟨Ext.refl _ _ _, fun hk => ?_⟩
    simp only [Nat.add_zero] at hk
    simp [hk]
  | succ fuel ih =>
    intro st0
    -- a leaf that is not `exhausted`, at a state extending `st0`
    have hQ : ∀ (o : Outcome) (st' : State m n), Ext Eset univ st0 st' → o ≠ .exhausted →
        Ext Eset univ st0 (o, st').2 ∧ (k ≤ st0.P.card + (fuel+1) → (o, st').1 ≠ .exhausted) :=
      fun o st' h ho => ⟨h, fun _ => ho⟩
    have h0 : Ext Eset univ st0 st0 := Ext.refl _ _ _
    unfold tree
    refine starBlock_leaves Eset true _ st0 _ (fun s hs => hQ _ s (h0.up hs) (by simp)) ?_
    intro sA hA
    refine endBlock_leaves Eset k _ sA (fun s hs => hQ _ s ((h0.up hA).up hs) (by simp)) ?_
    intro st hst hstP _
    have e1 : Ext Eset univ st0 st := (h0.up hA).up hst
    cases hcand : candidate Eset U st family 0 with
    | none => exact hQ _ st e1 (by simp)
    | some r =>
      obtain ⟨i, J⟩ := r
      have hel : Eligible Eset U st J := candidate_eligible Eset U st family 0 (i, J) hcand
      dsimp only
      have hstage : Ext Eset (∅ : Finset (E m n)) st { st with log := .stage i :: st.log } :=
        Ext.of_eq rfl rfl ⟨[_], rfl⟩
      refine commit_leaves Eset _ (fun e he => (mem_filter.mp (mem_toList.mp he)).1) _ _ ?_
      intro sC hC hin
      have e2 : Ext Eset univ st0 sC := (e1.up hstage).up hC
      refine endBlock_leaves Eset k _ sC (fun s hs => hQ _ s (e2.up hs) (by simp)) ?_
      intro st1 h1 h1P _
      have e3 : Ext Eset univ st0 st1 := e2.up h1
      refine starBlock_leaves Eset false _ st1 _ (fun s hs => hQ _ s (e3.up hs) (by simp)) ?_
      intro sS hS
      have e4 : Ext Eset univ st0 sS := e3.up hS
      refine endBlock_leaves Eset k _ sS (fun s hs => hQ _ s (e4.up hs) (by simp)) ?_
      intro st2 h2 h2P _
      have e5 : Ext Eset univ st0 st2 := e4.up h2
      refine testBlock_leaves Eset k _ st2 _ (fun s hs => hQ _ s (e5.up hs) (by simp)) ?_
      intro sT hT
      have e6 : Ext Eset univ st0 sT := e5.up hT
      refine endBlock_leaves Eset k _ sT (fun s hs => hQ _ s (e6.up hs) (by simp)) ?_
      intro st3 h3 h3P _
      have e7 : Ext Eset univ st0 st3 := e6.up h3
      by_cases hdec : Decided Eset U st3 J
      · simp only [hdec, ↓reduceIte]
        exact hQ _ st3 e7 (by simp)
      · simp only [hdec, ↓reduceIte]
        have hnextExt : Ext Eset (∅ : Finset (E m n)) st3
            { st3 with stage := st3.stage + 1, processed := J :: st3.processed } :=
          Ext.of_eq rfl rfl ⟨[], rfl⟩
        have hchain : st.P ⊆ st3.P :=
          (((((hstage.P_mono.trans hC.P_mono).trans h1.P_mono).trans hS.P_mono).trans
            h2.P_mono).trans hT.P_mono).trans h3.P_mono
        have hcov : ∀ e ∈ covering Eset J, e ∈ st3.P := fun e he =>
          h3.P_mono (hT.P_mono (h2.P_mono (hS.P_mono (h1.P_mono
            (hin e (mem_toList.mpr he))))))
        have hprog := progress hel hchain hcov hdec
        have hP0 : st0.P.card ≤ st.P.card := card_le_card e1.P_mono
        refine Leaves.mono (fun x hx => ⟨(e7.up hnextExt).trans hx.1 Subset.rfl Subset.rfl,
          fun hk => hx.2 ?_⟩) _ (ih _)
        show k ≤ st3.P.card + fuel
        omega

/-- **H5: exhausted leaves are unreachable from the root** (fuel `k + 1`), and every leaf's
state extends the empty state (so its `P ∪ E` is a matching when `E` is). -/
theorem root_leaves (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Leaves (fun x => x.1 ≠ .exhausted ∧ (IsMatching Eset → IsMatching (x.2.P ∪ Eset)))
      (root Eset U k family query sat) := by
  unfold root
  refine Leaves.mono (fun x hx => ⟨hx.2 (by simp), fun hE => hx.1.matching ?_⟩) _
    (tree_leaves Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩)
  simpa using hE

end TheoremP.Mobius.Stage
