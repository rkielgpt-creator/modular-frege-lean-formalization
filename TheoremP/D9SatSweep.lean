module

public import TheoremP.D9SatOrig
public import TheoremP.D9Replay
public import TheoremP.D9SupportFam
public import TheoremP.D9Agree
public import TheoremP.D9Partners
public import TheoremP.D9ScanOrder

@[expose] public section

/-!
# A saturation block on the actual D9 tree

The encoder queries in full-board order. The list is capped at 2k even
off the good event. If the block passes an uncut state to the next stage,
the list must have been exhaustive: 2k distinct covered vertices require
at least k edges. At every *executed* query the decoder can recover the
center on any augmentation still leaving that center free. Vertices in
the list covered as partners of earlier answers are skipped by the tree.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

variable {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
  (xs : List (Term (m+b) m))

/-- The full-board test depends only on the original processed terms. -/
def originalSat {a c : ℕ} (ys : List (Term a c)) : Finset (Vtx a c) :=
  univ.filter (SatOrig ys)

/-- The encoder sorts by the full-board key, not by the row and column
enumerations of the free board. -/
def satOrder (P : Finset (E (n+b) n)) :=
  scanOrder (vkey ∘ ρ.vertex) (vkey_injective.comp ρ.vertex.injective) (satOrigSet ρ xs P)

def satSweep (k : ℕ) (st : State (n+b) n) :=
  (satOrder ρ xs st.P).take (2*k)

theorem satSweep_length (k : ℕ) (st : State (n+b) n) :
    (satSweep ρ xs k st).length ≤ 2*k := List.length_take_le _ _

lemma satOrder_mem {P : Finset (E (n+b) n)} {w : Vtx (n+b) n} :
    w ∈ satOrder ρ xs P ↔ SatOrig xs (ρ.vertex w) ∧ FreeV P w := by
  rw [satOrder, scanOrder_mem, satOrigSet, mem_filter, and_iff_right (mem_univ _)]

/-- First-ness survives adding edges that avoid the actual center. -/
theorem isFirst_aug {a c : ℕ} {ys : List (Term a c)} {P A : Finset (E a c)} {w : Vtx a c}
    (h : IsFirst (augFree P ys) w) (hsub : P ⊆ A) (hw : Free A w) :
    IsFirst (augFree A ys) w := by
  refine ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h.1).2.1, hw⟩, ?_⟩
  intro u hu
  obtain ⟨hu', hs, hf⟩ := mem_filter.1 hu
  exact h.2 _ (mem_filter.2 ⟨hu', hs, fun e he => hf _ (hsub he)⟩)

/-- The decoder uses no free-board data, only the original processed terms
and its current augmented matching. -/
theorem satCenter_replay {a c : ℕ} {ys : List (Term a c)} {P A : Finset (E a c)}
    {w : Vtx a c} (h : IsFirst (augFree P ys) w) (hsub : P ⊆ A) (hw : Free A w) :
    satCenter originalSat (scanOrder vkey vkey_injective univ) ys A = some w := by
  have hh := isFirst_aug h hsub hw
  unfold satCenter
  apply find_first_of_minimum vkey vkey_injective _ w _ _
    _ (scanOrder_pairwise _ _ _) ((scanOrder_mem _ _).2 (mem_univ _))
  · simpa [originalSat, augFree] using hh.1
  · intro u hu
    exact hh.2 u (by simpa [originalSat, augFree] using hu)

/-- All pre- and post-answer states of the block, in chronological order.
Even the final step of a discarded branch has a valid center. -/
inductive SweepRun (start : State (n+b) n) : State (n+b) n → Prop where
  | refl : SweepRun start start
  | answer {s : State (n+b) n} {w : Vtx (n+b) n} {e : E (n+b) n}
    (run : SweepRun start s) (hat : At w e) (hf : FreeV s.P w)
    (hfirst : IsFirst (augFree (ρ.extend s.P) xs) (ρ.vertex w)) :
    SweepRun start {s with P := insert e s.P, log := .sat w e :: s.log}

private lemma sweepFirst {P : Finset (E (n+b) n)} {w : Vtx (n+b) n}
    {rest : List (Vtx (n+b) n)}
    (hs : SatOrig xs (ρ.vertex w)) (hf : FreeV P w)
    (hord : ∀ u ∈ rest, vkey (ρ.vertex w) ≤ vkey (ρ.vertex u))
    (hall : ∀ u, SatOrig xs (ρ.vertex u) → FreeV P u → u ∈ w :: rest) :
    IsFirst (augFree (ρ.extend P) xs) (ρ.vertex w) := by
  refine ⟨mem_filter.2 ⟨mem_univ _, hs, ?_⟩, ?_⟩
  · intro e he
    rcases mem_union.1 he with h | h
    · exact ρ.free w e h
    · exact (freeV_map ρ P w).2 hf e h
  · intro u hu
    obtain ⟨y, rfl, hy⟩ := augFree_sub ρ xs P _ (Subset.refl _) hu
    obtain ⟨-, hy', hf'⟩ := mem_filter.1 hy
    rcases List.mem_cons.1 (hall y hy' hf') with rfl | hy
    · exact le_rfl
    · exact hord y hy

private theorem sweepAux (Eset : Finset (E (n+b) n)) (start : State (n+b) n)
    {K : State (n+b) n → StList (n+b) n} {Q : State (n+b) n → Prop}
    (hdisc : ∀ s, SweepRun ρ xs start s → (∃ e ∈ s.P, e ∈ s.B) → Q s)
    (tail : List (Vtx (n+b) n)) :
    ∀ (ws : List (Vtx (n+b) n)) (s : State (n+b) n), SweepRun ρ xs start s →
      (ws ++ tail).Pairwise (fun u w => vkey (ρ.vertex u) ≤ vkey (ρ.vertex w)) →
      (∀ w ∈ ws, SatOrig xs (ρ.vertex w)) →
      (∀ w, SatOrig xs (ρ.vertex w) → FreeV s.P w → w ∈ ws ++ tail) →
      (∀ z, SweepRun ρ xs start z → s.P ⊆ z.P → (∀ w ∈ ws, ¬FreeV z.P w) →
        ∀ x ∈ K z, Q x) →
      ∀ x ∈ starBlockSt Eset true ws s K, Q x
  | [], s, hr, _, _, _, hk => hk s hr (Subset.refl _) (by simp)
  | w :: ws, s, hr, hsort, hs, hall, hk => by
    obtain ⟨hhead, hrest⟩ := List.pairwise_cons.1 hsort
    have next {u : State (n+b) n} (hu : SweepRun ρ xs start u)
        (hp : s.P ⊆ u.P) (hused : ¬FreeV u.P w) :
        ∀ x ∈ starBlockSt Eset true ws u K, Q x := by
      apply sweepAux Eset start hdisc tail ws u hu hrest
        (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      · intro y hy hyf
        have hy' := hall y hy (fun e he => hyf e (hp he))
        exact (List.mem_cons.1 hy').resolve_left (by rintro rfl; exact hused hyf)
      · intro z hz hsub hclosed
        refine hk z hz (Subset.trans hp hsub) ?_
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact fun h => hused (fun e he => h _ (hsub he))
        · exact hclosed _ hy'
    intro x hx
    by_cases hf : FreeV s.P w
    · have hfirst := sweepFirst ρ xs (hs w List.mem_cons_self) hf hhead hall
      simp only [starBlockSt, hf, ite_true] at hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
      by_cases he : At w e ∧ ¬Conflicts e (s.P ∪ Eset)
      · have hr' := SweepRun.answer hr he.1 hf hfirst
        by_cases hb : e ∈ s.B
        · simp only [he, hb, not_false_eq_true, and_self, ite_true, List.mem_singleton] at hx
          subst x
          exact hdisc _ hr' ⟨e, mem_insert_self _ _, hb⟩
        · simp only [he, hb, not_false_eq_true, and_self, ite_true, ite_false] at hx
          exact next hr' (subset_insert _ _)
            (fun h => h e (mem_insert_self _ _) he.1) _ hx
      · simp [he] at hx
    · simp only [starBlockSt, hf, ite_false] at hx
      exact next hr (Subset.refl _) hf _ hx

private lemma sweepLength {a c : ℕ} {P : Finset (E a c)} {ws : List (Vtx a c)}
    (hnd : ws.Nodup) (hused : ∀ w ∈ ws, ¬FreeV P w) : ws.length ≤ 2*P.card := by
  have hsub : ws.toFinset ⊆ ends P := by
    intro w hw
    have hne := hused w (List.mem_toFinset.1 hw)
    unfold FreeV at hne
    push Not at hne
    obtain ⟨e, he, hat⟩ := hne
    cases w with
    | inl i => exact mem_union_left _ (mem_image.2 ⟨e, he, congrArg Sum.inl hat⟩)
    | inr j => exact mem_union_right _ (mem_image.2 ⟨e, he, congrArg Sum.inr hat⟩)
  simpa only [List.toFinset_card_of_nodup hnd] using (card_le_card hsub).trans (ends_card P)

/-- The capped saturation policy is exhaustive whenever the continuation
can still begin an ordinary stage. Its logged centers are the actual
minima, even along branches eventually discarded at a forbidden answer. -/
theorem satSweep_block (Eset : Finset (E (n+b) n)) (k : ℕ) (st : State (n+b) n)
    {K : State (n+b) n → StList (n+b) n} {Q : State (n+b) n → Prop}
    (hdisc : ∀ s, SweepRun ρ xs st s → (∃ e ∈ s.P, e ∈ s.B) → Q s)
    (hK : ∀ z, SweepRun ρ xs st z → st.P ⊆ z.P →
      (z.P.card < k → ∀ w, FreeV z.P w → ¬SatOrig xs (ρ.vertex w)) →
      ∀ x ∈ K z, Q x) :
    ∀ x ∈ starBlockSt Eset true (satSweep ρ xs k st) st K, Q x := by
  let all := satOrder ρ xs st.P
  have he : satSweep ρ xs k st ++ all.drop (2*k) = all := List.take_append_drop _ all
  refine sweepAux ρ xs Eset st hdisc (all.drop (2*k)) _ _ .refl ?_ ?_ ?_ ?_
  · rw [he]
    exact scanOrder_pairwise _ _ _
  · exact fun w hw => ((satOrder_mem ρ xs).1 (List.mem_of_mem_take hw)).1
  · rw [he]
    exact fun w hs hf => (satOrder_mem ρ xs).2 ⟨hs, hf⟩
  · intro z hr hsub hused
    refine hK z hr hsub ?_
    intro hk w hf hs
    have hw : w ∈ all := (satOrder_mem ρ xs).2 ⟨hs, fun e he => hf _ (hsub he)⟩
    have hnd : all.Nodup := scanOrder_nodup _ _ _
    have hlen := sweepLength (ws := all.take (2*k)) hnd.take hused
    rw [List.length_take] at hlen
    have hlt : all.length ≤ 2*k := by omega
    apply hused w _ hf
    change w ∈ all.take (2*k)
    rwa [List.take_of_length_le hlt]

end TheoremP.Mobius.Stage
end

/-!
# Exhaustion and saturation replay at every step of a cut witness

The original list corresponds positionally to the restricted family.
The log is newest first. The saturated set depends only on the union
of the original diffuse parts, independently of their order.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
variable {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
  (base : List (Term (m+b) m))

/-- Read the original terms through the logged stage indices. -/
def sweepPolicy (k : ℕ) (s : State (n+b) n) : List (Vtx (n+b) n) :=
  satSweep ρ (stageOrig base s.log) k s

theorem sweepPolicy_length (k : ℕ) (s : State (n+b) n) :
    (sweepPolicy ρ base k s).length ≤ 2*k :=
  satSweep_length _ _ _ _

/-- At a stage no free vertex is saturated. Each recorded saturation
step uses the first free saturated vertex. -/
def SweepCheck (l : List (Step (n+b) n)) : Step (n+b) n → Prop
  | .commit e => e ∉ logP l
  | .star w e => At w e ∧ FreeV (logP l) w
  | .stage _ => ∀ w, FreeV (logP l) w → ¬SatOrig (stageOrig base l) (ρ.vertex w)
  | .sat w e => At w e ∧ FreeV (logP l) w ∧
      IsFirst (augFree (ρ.extend (logP l)) (stageOrig base l)) (ρ.vertex w)
  | _ => True

def SweepLog (l : List (Step (n+b) n)) : Prop :=
  ∀ newer a older, l = newer ++ a :: older → SweepCheck ρ base older a

def SweepOK (s : State (n+b) n) : Prop := s.P = logP s.log ∧ SweepLog ρ base s.log

variable {ρ base} in
private theorem sweep_cons {s : State (n+b) n} (hs : SweepOK ρ base s)
    (a : Step (n+b) n) (P B : Finset (E (n+b) n))
    (he : P = logP (a :: s.log)) (hc : SweepCheck ρ base s.log a) :
    SweepOK ρ base ⟨P, B, s.stage, s.processed, a :: s.log⟩ := by
  refine ⟨he, ?_⟩
  intro newer x older h
  cases newer with
  | nil =>
    change a :: s.log = x :: older at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hc
  | cons y ys => exact hs.2 ys x older (List.cons.inj h).2

variable {ρ base} in
private theorem sweep_cut {s : State (n+b) n} (hs : SweepOK ρ base s) :
    SweepOK ρ base {s with log := .cut s.P s.B :: s.log} :=
  sweep_cons hs (.cut s.P s.B) _ _ (by rw [logP, hs.1]) trivial

variable {ρ base} in
private theorem sweep_run {s u : State (n+b) n} (hs : SweepOK ρ base s)
    (hr : SweepRun ρ (stageOrig base s.log) s u) :
    SweepOK ρ base u ∧ stageOrig base u.log = stageOrig base s.log := by
  induction hr with
  | refl => exact ⟨hs, rfl⟩
  | @answer u w e h hat hf hfirst ih =>
    refine ⟨sweep_cons ih.1 (.sat w e) _ _ (by rw [logP, ih.1.1]) ?_, ?_⟩
    · rw [SweepCheck, ← ih.1.1, ih.2]
      exact ⟨hat, hf, hfirst⟩
    · simpa only [stageOrig] using ih.2

section Blocks
variable (Eset U : Finset (E (n+b) n)) (k : ℕ)
local notation "OK" => SweepOK ρ base

private def KeepSweep (K : State (n+b) n → StList (n+b) n) : Prop :=
  ∀ s, OK s → ∀ y ∈ K s, OK y

private lemma sweep_commit {K : State (n+b) n → StList (n+b) n}
    (hK : KeepSweep ρ base K) :
    ∀ es s, OK s → ∀ y ∈ commitSt es s K, OK y
  | [], s, hs => hK s hs
  | e :: es, s, hs => by
    simp only [commitSt]
    split_ifs with he
    · exact sweep_commit hK es s hs
    · exact sweep_commit hK es _
        (sweep_cons hs (.commit e) _ _ (by rw [logP, hs.1]) (by rwa [SweepCheck, ← hs.1]))

private lemma sweep_stars {K : State (n+b) n → StList (n+b) n}
    (hK : KeepSweep ρ base K) :
    ∀ ws s, OK s → ∀ y ∈ starBlockSt Eset false ws s K, OK y
  | [], s, hs => hK s hs
  | w :: ws, s, hs => by
    intro y hy
    by_cases hf : FreeV s.P w
    · simp only [starBlockSt, hf, ite_true, Bool.false_eq_true, ite_false] at hy
      obtain ⟨e, -, hy⟩ := List.mem_flatMap.1 hy
      split at hy
      · rename_i he
        have hs' := sweep_cons hs (.star w e) (insert e s.P) s.B
          (by rw [logP, hs.1]) (by rw [SweepCheck, ← hs.1]; exact ⟨he.1,hf⟩)
        split at hy
        · rw [List.mem_singleton] at hy
          exact hy ▸ hs'
        · exact sweep_stars hK ws _ hs' _ hy
      · simp at hy
    · simp only [starBlockSt, hf, ite_false] at hy
      exact sweep_stars hK ws s hs y hy

private lemma sweep_tests {K : State (n+b) n → StList (n+b) n}
    (hK : KeepSweep ρ base K) :
    ∀ es s, OK s → ∀ y ∈ testBlockSt Eset k es s K, OK y
  | [], s, hs => hK s hs
  | e :: es, s, hs => by
    have next : ∀ z, OK z → ∀ y ∈ (z :: (if k ≤ z.P.card then [] else
        testBlockSt Eset k es {z with log := .cut z.P z.B :: z.log} K)), OK y := by
      intro z hz y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hz
      · split_ifs at hy
        · simp at hy
        · exact sweep_tests hK es _ (sweep_cut hz) _ hy
    simp only [testBlockSt]
    split
    · exact sweep_tests hK es s hs
    split
    · exact next _ (sweep_cons hs (.force e) (insert e s.P) s.B (by rw [logP, hs.1]) trivial)
    split
    · exact next _ (sweep_cons hs (.absent e) s.P (insert e s.B) (by rw [logP, hs.1]) trivial)
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact next _ (sweep_cons hs (.absent e) s.P (insert e s.B) (by rw [logP, hs.1]) trivial) _ h
      · exact next _ (sweep_cons hs (.present e) (insert e s.P) s.B (by rw [logP, hs.1]) trivial) _ h

private lemma sweep_end {K : State (n+b) n → StList (n+b) n}
    (hK : KeepSweep ρ base K) : KeepSweep ρ base (endBlockSt k K) := by
  intro s hs y hy
  simp only [endBlockSt] at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hs
  · split_ifs at hy
    · simp at hy
    · exact hK _ (sweep_cut hs) _ hy

/-- Equality of the state with the replayed positive set, first-ness at
every exceptional answer, and exhaustion at every subsequent stage. -/
theorem sweep_treeSt (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)) :
    ∀ fuel st, OK st →
      ∀ y ∈ treeSt Eset U k fam query (sweepPolicy ρ base k) fuel st, OK y
  | 0, st, hs => by simpa only [treeSt, List.mem_singleton, forall_eq] using hs
  | fuel+1, st, hs => by
    simp only [treeSt, sweepPolicy]
    refine satSweep_block ρ _ Eset k st (Q := OK) (fun _ h _ => (sweep_run hs h).1) ?_
    intro z hr _ hfree y hy
    obtain ⟨hz, heq⟩ := sweep_run hs hr
    simp only [endBlockSt] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    split at hy <;> rename_i hc
    · simp at hy
    let z' : State (n+b) n := { z with log := .cut z.P z.B :: z.log }
    have hz' : OK z' := sweep_cut hz
    revert hy
    cases candidate Eset U {z with log := .cut z.P z.B :: z.log} fam 0 with
    | none => intro hy; simp at hy; exact hy ▸ hz'
    | some q =>
      obtain ⟨i, J⟩ := q
      intro hy
      let zS := {z' with log := .stage i :: z'.log}
      have hzS : OK zS := by
        refine sweep_cons hz' (.stage i) _ _ (by rw [logP, hz'.1]) ?_
        rw [SweepCheck, ← hz'.1]
        simpa only [z', stageOrig, heq] using hfree (by omega)
      refine sweep_commit ρ base ?_ _ zS hzS y hy
      refine sweep_end ρ base k ?_
      intro t ht
      refine sweep_stars ρ base Eset ?_ _ t ht
      refine sweep_end ρ base k ?_
      intro u hu
      refine sweep_tests ρ base Eset k ?_ _ u hu
      refine sweep_end ρ base k ?_
      intro v hv x hx
      try dsimp only at hx
      split_ifs at hx
      · simp at hx; exact hx ▸ hv
      · exact sweep_treeSt fam query fuel {v with stage := v.stage + 1, processed := J :: v.processed} hv x hx

end Blocks
end TheoremP.Mobius.Stage
end

/-!
# Reading the sweep at a concrete support witness

The floor and density estimates are independent of these identities.
The original list is filtered to the surviving source positions exactly
as in `aliveFamily`, before its terms are pulled.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

variable {m n b : ℕ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Tm" => Term (n+b) n
local notation "Vs" => Vtx (n+b) n
local notation "Ed" => E (n+b) n

/-- A single policy per original family, before the random restriction. -/
def sweepFor (base : List (Term (m+b) m)) (k : ℕ) (ρ : Rs) (s : St) : List Vs :=
  sweepPolicy ρ (base.filter fun x => decide (Alive ρ x)) k s

theorem sweepFor_length (base : List (Term (m+b) m)) (k : ℕ)
    (ρ : Rs) (s : St) : (sweepFor base k ρ s).length ≤ 2*k :=
  sweepPolicy_length _ _ _ _

/-- All source indices can be read directly at the designated witness. -/
theorem sweep_supWit (base : List (Term (m+b) m)) (ks k D : ℕ)
    (query : Rs → St → Tm → List Vs) (x : Σ _ : Rs, Finset Ed) :
    SweepLog x.1 (base.filter fun J => decide (Alive x.1 J))
      (supWit ks k D (fun ρ => aliveFamily ρ base) query (sweepFor base k) x).log := by
  rw [supWit]
  split_ifs with h
  · have hc := Classical.choose_spec (exists_cut_of_mem h)
    have h0 : SweepOK x.1 (base.filter fun J => decide (Alive x.1 J))
        (⟨∅,∅,0,[],[]⟩ : St) := ⟨rfl, fun a s l he => by simp at he⟩
    exact (sweep_treeSt _ _ _ _ _ _ _ _ _ h0 _ hc.2.1).2
  · exact fun a s l he => by simp at he

variable {ρ : Restriction (m+b) m (n+b) n} {base : List (Term (m+b) m)} {l : List (Step (n+b) n)}

/-- Link 3. Immediately before each ordinary stage, every free vertex
fails the original-degree test for the processed union. -/
theorem SweepLog.exhausted (h : SweepLog ρ base l)
    {newer older : List (Step (n+b) n)} {i : ℕ} (he : l = newer ++ .stage i :: older)
    {w : Vs} (hw : FreeV (logP older) w) :
    ¬SatOrig (stageOrig base older) (ρ.vertex w) :=
  h newer (.stage i) older he w hw

/-- The actual logged center is found by the decoder on any augmentation
which has not used that center. This includes skipped vertices earlier in
the encoder's scan, whose partners have already been answered. -/
theorem SweepLog.center (h : SweepLog ρ base l)
    {newer older : List (Step (n+b) n)} {w : Vs} {e : Ed} (he : l = newer ++ .sat w e :: older)
    {Aug : Finset (E (m+b) m)} (hsub : ρ.extend (logP older) ⊆ Aug)
    (hw : Free Aug (ρ.vertex w)) :
    satCenter originalSat (scanOrder vkey vkey_injective univ)
      (stageOrig base older) Aug = some (ρ.vertex w) := by
  have hc := h newer (.sat w e) older he
  rw [SweepCheck] at hc
  exact satCenter_replay hc.2.2 hsub hw

end TheoremP.Mobius.Stage
end

/-!
# The answer center stays free in the decoder's augmentation

Use the entire support to exclude fictitious partners and the actual log
to exclude a second use of the answer as a star center or a commitment.
Any subset of the pending insertions is allowed.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
variable {m n b : ℕ}
local notation "Ed" => E (n+b) n
local notation "Vs" => Vtx (n+b) n
local notation "Steps" => List (Step (n+b) n)
variable {ρ : Restriction (m+b) m (n+b) n} {base : List (Term (m+b) m)}
    {l newer older : List (Step (n+b) n)} {w : Vtx (n+b) n} {e : E (n+b) n}

private lemma logP_sat_mem (pre suf : Steps) (x : Vs) (f : Ed) :
    f ∈ logP (pre ++ .sat x f :: suf) := by simp [logP_append, logP]

private lemma logP_commit_mem {f : Ed} (h : Step.commit f ∈ l) : f ∈ logP l := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp [logP_append, logP]

private lemma logP_star_mem {f : Ed} {x : Vs} (h : Step.star x f ∈ l) : f ∈ logP l := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp [logP_append, logP]

private theorem SweepLog.no_commit (h : SweepLog ρ base l)
    (he : l = newer ++ .sat w e :: older) (ha : At w e) (hf : FreeV (logP older) w) :
    Step.commit e ∉ l := by
  intro hc
  rw [he, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hc
    rw [List.append_assoc] at he
    exact (h u (.commit e) (v ++ .sat w e :: older) he) (logP_sat_mem v older w e)
  · cases hc
  · exact hf e (logP_commit_mem hc) ha

private theorem SweepLog.no_star (h : SweepLog ρ base l)
    (he : l = newer ++ .sat w e :: older) (ha : At w e) (hf : FreeV (logP older) w)
    (f : Ed) : Step.star w f ∉ l := by
  intro hc
  obtain ⟨r,s,he'⟩ := List.append_of_mem hc
  have hstar := h r (.star w f) s he'
  rw [SweepCheck] at hstar
  rw [he, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hc
    rw [List.append_assoc] at he
    have hh := h u (.star w f) (v ++ .sat w e :: older) he
    rw [SweepCheck] at hh
    exact hh.2 _ (logP_sat_mem v older w e) ha
  · cases hc
  · exact hf f (logP_star_mem hc) hstar.1

/-- A pending insertion is a commitment or a fictitious answer paired
at an actual class center with a partner outside the support. -/
def SweepExtra (l : Steps) (T : Finset Ed) (f : Ed) : Prop :=
  Step.commit f ∈ l ∨ ∃ v z g, Step.star v g ∈ l ∧ z ∉ ends T ∧ pairEdge v z = some f

private lemma sweep_pair_endpoint {x y : Vs} {f : Ed} (hp : pairEdge x y = some f)
    (ha : At w f) : w = x ∨ w = y := by
  cases x <;> cases y <;> simp [pairEdge] at hp <;> subst f <;> cases w <;>
    simp [At] at ha ⊢ <;> exact ha.symm

/-- Every intermediate augmentation in the decoder can keep any subset of
future commitments and any subset of pending fictitious answers. -/
theorem SweepLog.center_augmented (h : SweepLog ρ base l)
    (he : l = newer ++ .sat w e :: older) {T : Finset Ed}
    (ht : IsMatching T) (hlog : logP l ⊆ T)
    (extras : Finset Ed) (hex : ∀ f ∈ extras, SweepExtra l T f) :
    satCenter originalSat (scanOrder vkey vkey_injective univ)
      (stageOrig base older) (ρ.extend (logP older ∪ extras)) = some (ρ.vertex w) := by
  have hc := h newer (.sat w e) older he
  rw [SweepCheck] at hc
  obtain ⟨ha,hf,-⟩ := hc
  have heT : e ∈ T := hlog (by rw [he]; exact logP_sat_mem newer older w e)
  have hw : w ∈ ends T := by
    cases w with
    | inl i => exact mem_union_left _ (mem_image.2 ⟨e,heT,congrArg Sum.inl ha⟩)
    | inr j => exact mem_union_right _ (mem_image.2 ⟨e,heT,congrArg Sum.inr ha⟩)
  refine h.center he (union_subset_union (Subset.refl _)
    (map_subset_map.2 (subset_union_left))) ?_
  refine free_union.2 ⟨ρ.free w, (freeV_map ρ _ _).2 ?_⟩
  intro f hm hax
  rcases mem_union.1 hm with hm | hm
  · exact hf _ hm hax
  rcases hex f hm with hcom | ⟨x,y,g,hs,hy,hp⟩
  · have hfe : f = e := at_unique ht heT (hlog (logP_commit_mem hcom)) ha hax
    exact h.no_commit he ha hf (hfe ▸ hcom)
  · rcases sweep_pair_endpoint hp hax with h' | h'
    · exact h.no_star he ha hf g (h'.symm ▸ hs)
    · exact hy (h' ▸ hw)

end TheoremP.Mobius.Stage
end
