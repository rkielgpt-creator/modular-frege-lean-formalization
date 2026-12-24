module

public import TheoremP.D9Replay
public import TheoremP.D9Snap
public import TheoremP.D9WordsCount
public import TheoremP.D9Labels

@[expose] public section

/-!
# The l. 98 tree fact: a later commitment never lies in `C(J)`

Prior art checked (23 Dec, 00:35 UTC): `D9StageCount` (constant seat) has the block-lemma pattern
over `treeSt` for `Gr`; `D9Replay.logP`/`logP_append` (second seat) give the edges a log puts in
`P`; `D9StageInv` (third seat) has `Ext` over the leaf tree.  None states the fact below, which
the lead assigned to the constant seat (00:24 UTC).  No other seat's file is edited.

MS l. 98: "A future commitment cannot hit `C(J)`: its endpoints remain free throughout this
stage, and the edge would have been forced present during the full residual tests."  In the
tree: the stage's test block runs over all of `C(J)`; an `E` edge of `C(J)` not yet in `P`
is forced into `P` (`B` never holds an `E` edge), and a commitment only ever adds an edge
not already in `P`.  So once a later stage starts, every `E` edge of `C(J)` is in `P`, and no
later commitment is one of them.

* `Inv Eset fam s`: `s.P = logP s.log`, `B` has no `E` edge, every logged commitment was new
  and in `E` (`Fresh`), and before every stage marker all earlier stages are done (`Closed`:
  their terms' `E` edges of `C` are in `logP` of the log so far).
* `inv_treeSt`: every snapshot of `treeSt` from a state with `Inv` and `Done` has `Inv`.
* `late_commit_not_in_C`: in the log of a state with `Inv`, a commitment logged after a stage
  marker that itself follows the stage of `J = fam[i]` is not in `C(J)`.
* `tree_fact`: the same for every cut state of the root tree, and `Disjoint J.C Fc` for any
  set `Fc` of such commitments.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n : ℕ}

/-! ## The invariant -/

/-- Every logged commitment was new and an `E` edge. -/
def Fresh (Eset : Finset (E m n)) (l : List (Step m n)) : Prop :=
  ∀ newer e older, l = newer ++ .commit e :: older → e ∉ logP older ∧ e ∈ Eset

/-- Every stage in the log is done: its term's `E` edges of `C` are in `logP` of the log. -/
def Done (Eset : Finset (E m n)) (fam : List (Term m n)) (l : List (Step m n)) : Prop :=
  ∀ mid i older, l = mid ++ .stage i :: older → ∀ J, fam[i]? = some J →
    ∀ e ∈ J.C, e ∈ Eset → e ∈ logP l

/-- Before every stage marker, the earlier stages are done. -/
def Closed (Eset : Finset (E m n)) (fam : List (Term m n)) (l : List (Step m n)) : Prop :=
  ∀ newer j rest, l = newer ++ .stage j :: rest → Done Eset fam rest

/-- A commitment step. -/
def isCommit : Step m n → Bool
  | .commit _ => true
  | _ => false

/-- The committed edges of a log. -/
def cmts : List (Step m n) → Finset (E m n)
  | [] => ∅
  | .commit e :: l => insert e (cmts l)
  | _ :: l => cmts l

/-- At every stage marker the stage's term is the candidate at the stage start
(`P = logP` of the earlier log; the candidate depends on `P` only). -/
def StageOK (Eset U : Finset (E m n)) (fam : List (Term m n)) (l : List (Step m n)) : Prop :=
  ∀ pre i suf, l = pre ++ .stage i :: suf → ∃ J, ∀ st : State m n, st.P = logP suf →
    candidate Eset U st fam 0 = some (i, J)

/-- A commitment logged in the segment of a stage covers that stage's term. -/
def CovOK (Eset : Finset (E m n)) (fam : List (Term m n)) (l : List (Step m n)) : Prop :=
  ∀ newer e mid i suf, l = newer ++ .commit e :: mid ++ .stage i :: suf →
    (∀ x ∈ mid, isStageStep x = false) → ∀ J, fam[i]? = some J → e ∈ covering Eset J

/-- Once a stage's commitment block is over, its term's covering edges are in `P` at the stage
start or committed since. -/
def SegOK (Eset : Finset (E m n)) (fam : List (Term m n)) (l : List (Step m n)) : Prop :=
  ∀ pre i suf, l = pre ++ .stage i :: suf → (∃ y ∈ pre, isCommit y = false) →
    ∀ J, fam[i]? = some J → covering Eset J ⊆ logP suf ∪ cmts pre

/-- Every logged star answer is at its center. -/
def StarOK (l : List (Step m n)) : Prop :=
  ∀ newer w e older, l = newer ++ .star w e :: older → At w e

/-- The invariant of a path state. -/
def Inv (Eset U : Finset (E m n)) (fam : List (Term m n)) (s : State m n) : Prop :=
  s.P = logP s.log ∧ (∀ e ∈ s.B, e ∉ Eset) ∧ Fresh Eset s.log ∧ Closed Eset fam s.log ∧
    StageOK Eset U fam s.log ∧ CovOK Eset fam s.log ∧ SegOK Eset fam s.log ∧ StarOK s.log

/-- Outside a commitment block: if the latest stage has only commitments after it, its term's
covering edges are in `P`. -/
def CutReady (Eset : Finset (E m n)) (fam : List (Term m n)) (s : State m n) : Prop :=
  ∀ pre i suf, s.log = pre ++ .stage i :: suf → (∀ y ∈ pre, isCommit y = true) →
    ∀ J, fam[i]? = some J → covering Eset J ⊆ s.P

/-! ## Small list facts -/

lemma cmts_sub_logP : ∀ l : List (Step m n), cmts l ⊆ logP l
  | [] => by simp [cmts]
  | s :: l => by
    cases s <;> simp only [cmts, logP] <;>
      first
      | exact (cmts_sub_logP l).trans (subset_insert _ _)
      | exact insert_subset_insert _ (cmts_sub_logP l)
      | exact cmts_sub_logP l

lemma logP_eq_cmts : ∀ l : List (Step m n), (∀ y ∈ l, isCommit y = true) → logP l = cmts l
  | [], _ => rfl
  | s :: l, h => by
    have hs := h s List.mem_cons_self
    have hl := logP_eq_cmts l fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases s <;> simp [isCommit] at hs
    simp [logP, cmts, hl]

lemma cmts_cons_sub (x : Step m n) (l : List (Step m n)) : cmts l ⊆ cmts (x :: l) := by
  cases x <;> simp only [cmts] <;> first | exact subset_insert _ _ | exact Subset.rfl

lemma cmts_cons_of_ne (x : Step m n) (hx : isCommit x = false) (l : List (Step m n)) :
    cmts (x :: l) = cmts l := by
  cases x <;> simp [isCommit] at hx <;> rfl

lemma mem_cmts : ∀ {l : List (Step m n)} {e : E m n}, e ∈ cmts l →
    ∃ a b, l = a ++ .commit e :: b
  | [], e, h => by simp [cmts] at h
  | s :: l, e, h => by
    cases s with
    | commit f =>
      simp only [cmts, mem_insert] at h
      rcases h with rfl | h
      · exact ⟨[], l, rfl⟩
      · obtain ⟨a, b, rfl⟩ := mem_cmts h; exact ⟨.commit f :: a, b, rfl⟩
    | star w f => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | sat w f => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | present f => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | absent f => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | force f => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | cut P B => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩
    | stage j => obtain ⟨a, b, rfl⟩ := mem_cmts (l := l) h; exact ⟨_ :: a, b, rfl⟩

lemma noStage_or : ∀ l : List (Step m n),
    (∀ x ∈ l, isStageStep x = false) ∨ ∃ a j b, l = a ++ .stage j :: b
  | [] => Or.inl (by simp)
  | s :: l => by
    by_cases hs : isStageStep s = false
    · rcases noStage_or l with h | ⟨a, j, b, rfl⟩
      · exact Or.inl fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hs
          · exact h x hx
      · exact Or.inr ⟨s :: a, j, b, rfl⟩
    · cases s <;> simp [isStageStep] at hs
      exact Or.inr ⟨[], _, l, rfl⟩

lemma candidate_congr (Eset U : Finset (E m n)) {st st' : State m n} (h : st.P = st'.P) :
    ∀ (L : List (Term m n)) (i0 : ℕ), candidate Eset U st L i0 = candidate Eset U st' L i0
  | [], _ => rfl
  | J :: L, i0 => by
    have hE : Eligible Eset U st J ↔ Eligible Eset U st' J := by
      simp only [Eligible, bitZero, h]
    simp only [candidate, hE, candidate_congr Eset U h L (i0+1)]

/-! ## One step -/

lemma fresh_cons {Eset : Finset (E m n)} {l : List (Step m n)} (x : Step m n)
    (hx : ∀ e, x ≠ .commit e) (h : Fresh Eset l) : Fresh Eset (x :: l) := by
  intro newer e older hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · exact absurd (List.cons.inj h2).1 (fun h => hx e h.symm)
  · exact h a' e older h2

lemma fresh_commit {Eset : Finset (E m n)} {l : List (Step m n)} {e : E m n}
    (he : e ∉ logP l) (hE : e ∈ Eset) (h : Fresh Eset l) : Fresh Eset (.commit e :: l) := by
  intro newer f older hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · obtain ⟨h3, h4⟩ := List.cons.inj h2
    cases h3; subst h4; exact ⟨he, hE⟩
  · exact h a' f older h2

lemma closed_cons {Eset : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (x : Step m n) (hx : isStageStep x = false) (h : Closed Eset fam l) :
    Closed Eset fam (x :: l) := by
  intro newer j rest hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · rw [← (List.cons.inj h2).1] at hx; simp [isStageStep] at hx
  · exact h a' j rest h2

lemma closed_stage {Eset : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (i : ℕ) (hd : Done Eset fam l) (h : Closed Eset fam l) : Closed Eset fam (.stage i :: l) := by
  intro newer j rest hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · rw [(List.cons.inj h2).2]; exact hd
  · exact h a' j rest h2

/-- A stage-free part. -/
def NoStage (l : List (Step m n)) : Prop := ∀ x ∈ l, isStageStep x = false

lemma split_noStage {new l mid older : List (Step m n)} {i : ℕ} (hn : NoStage new)
    (h : new ++ l = mid ++ .stage i :: older) :
    ∃ mid', mid = new ++ mid' ∧ l = mid' ++ .stage i :: older := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1, h2⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil] at h1
      simp only [List.nil_append] at h2
      exact ⟨[], by rw [h1]; simp, by rw [← h2]; simp⟩
    | cons y c'' =>
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      have := hn (.stage i) (by rw [h1]; simp)
      simp [isStageStep] at this

lemma done_mono {Eset : Finset (E m n)} {fam : List (Term m n)} {l new : List (Step m n)}
    (hn : NoStage new) (h : Done Eset fam l) : Done Eset fam (new ++ l) := by
  intro mid i older hl J hJ e he hE
  obtain ⟨mid', -, h2⟩ := split_noStage hn hl
  rw [logP_append]
  exact mem_union_right _ (h mid' i older h2 J hJ e he hE)

lemma done_extend {Eset : Finset (E m n)} {fam : List (Term m n)} {l new : List (Step m n)}
    {i : ℕ} (hn : NoStage new) (h : Done Eset fam l)
    (hcur : ∀ J, fam[i]? = some J → ∀ e ∈ J.C, e ∈ Eset → e ∈ logP (new ++ .stage i :: l)) :
    Done Eset fam (new ++ .stage i :: l) := by
  intro mid i₂ older hl J hJ e he hE
  obtain ⟨mid', -, h2⟩ := split_noStage hn hl
  cases mid' with
  | nil =>
    obtain ⟨h3, -⟩ := List.cons.inj h2
    cases h3
    exact hcur J hJ e he hE
  | cons y mid'' =>
    obtain ⟨-, h4⟩ := List.cons.inj h2
    rw [logP_append]
    exact mem_union_right _ (by
      show e ∈ logP (Step.stage i :: l)
      exact h mid'' i₂ older h4 J hJ e he hE)

/-! ## The relation along a block -/

/-- `s` follows `st` inside the blocks of one stage. -/
structure Rel (st s : State m n) : Prop where
  P : st.P ⊆ s.P
  B : st.B ⊆ s.B
  log : ∃ new, s.log = new ++ st.log ∧ NoStage new

lemma Rel.refl (st : State m n) : Rel st st := ⟨Subset.rfl, Subset.rfl, ⟨[], rfl, by simp [NoStage]⟩⟩

lemma Rel.trans {a b c : State m n} (h : Rel a b) (h' : Rel b c) : Rel a c := by
  obtain ⟨l1, e1, n1⟩ := h.log
  obtain ⟨l2, e2, n2⟩ := h'.log
  refine ⟨h.P.trans h'.P, h.B.trans h'.B, ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc], ?_⟩⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact n2 x hx
  · exact n1 x hx

lemma Rel.step {st : State m n} (x : Step m n) (hx : isStageStep x = false)
    (P' B' : Finset (E m n)) (g : ℕ) (pr : List (Term m n)) (hP : st.P ⊆ P') (hB : st.B ⊆ B') :
    Rel st ⟨P', B', g, pr, x :: st.log⟩ :=
  ⟨hP, hB, ⟨[x], rfl, by simpa [NoStage] using hx⟩⟩

/-! ## The new clauses under one step -/

lemma stageOK_cons {Eset U : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (x : Step m n) (hx : isStageStep x = false) (h : StageOK Eset U fam l) :
    StageOK Eset U fam (x :: l) := by
  intro pre i suf hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · rw [← (List.cons.inj h2).1] at hx; simp [isStageStep] at hx
  · exact h a' i suf h2

lemma stageOK_stage {Eset U : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (i : ℕ) (hnew : ∃ J, ∀ st : State m n, st.P = logP l → candidate Eset U st fam 0 = some (i, J))
    (h : StageOK Eset U fam l) : StageOK Eset U fam (.stage i :: l) := by
  intro pre j suf hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · obtain ⟨h3, h4⟩ := List.cons.inj h2
    cases h3; subst h4; exact hnew
  · exact h a' j suf h2

lemma covOK_cons {Eset : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (x : Step m n) (hx : isCommit x = false) (h : CovOK Eset fam l) :
    CovOK Eset fam (x :: l) := by
  intro newer e mid i suf hl hmid J hJ
  simp only [List.append_assoc, List.cons_append] at hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · rw [← (List.cons.inj h2).1] at hx; simp [isCommit] at hx
  · exact h a' e mid i suf (by rw [h2]; simp) hmid J hJ

lemma covOK_commit {Eset : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    {e : E m n} (hlat : ∀ mid i suf, l = mid ++ .stage i :: suf →
      (∀ x ∈ mid, isStageStep x = false) → ∀ J, fam[i]? = some J → e ∈ covering Eset J)
    (h : CovOK Eset fam l) : CovOK Eset fam (.commit e :: l) := by
  intro newer f mid i suf hl hmid J hJ
  simp only [List.append_assoc, List.cons_append] at hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · obtain ⟨h3, h4⟩ := List.cons.inj h2
    cases h3
    exact hlat mid i suf h4.symm hmid J hJ
  · exact h a' f mid i suf (by rw [h2]; simp) hmid J hJ

lemma segOK_commit {Eset : Finset (E m n)} {fam : List (Term m n)} {l : List (Step m n)}
    (e : E m n) (h : SegOK Eset fam l) : SegOK Eset fam (.commit e :: l) := by
  intro pre i suf hl hy J hJ
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · cases (List.cons.inj h2).1
  · obtain ⟨y, hy, hyc⟩ := hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [isCommit] at hyc
    · exact (h a' i suf h2 ⟨y, hy, hyc⟩ J hJ).trans
        (union_subset_union Subset.rfl (cmts_cons_sub _ _))

lemma segOK_noncommit {Eset : Finset (E m n)} {fam : List (Term m n)} {st : State m n}
    (x : Step m n) (hx : isCommit x = false) (hP : st.P = logP st.log)
    (hcr : CutReady Eset fam st) (h : SegOK Eset fam st.log) : SegOK Eset fam (x :: st.log) := by
  intro pre i suf hl hy J hJ
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · simp at hy
  · rw [cmts_cons_of_ne x hx]
    by_cases hc : ∃ y ∈ a', isCommit y = false
    · exact h a' i suf h2 hc J hJ
    · push Not at hc
      have hcv := hcr a' i suf h2 (fun y hy => by simpa using hc y hy) J hJ
      rw [hP, h2, logP_append, logP_eq_cmts a' (fun y hy => by simpa using hc y hy)] at hcv
      rw [union_comm]
      refine hcv.trans ?_
      simp [logP]

lemma cutReady_cons {Eset : Finset (E m n)} {fam : List (Term m n)} {st s : State m n}
    (x : Step m n) (hx : isCommit x = false) (hs : isStageStep x = false)
    (hl : s.log = x :: st.log) : CutReady Eset fam s := by
  intro pre i suf hl' hall J hJ
  rw [hl] at hl'
  rcases List.cons_eq_append_iff.1 hl' with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · rw [← (List.cons.inj h2).1] at hs; simp [isStageStep] at hs
  · have := hall x List.mem_cons_self
    rw [hx] at this; exact absurd this (by decide)

lemma starOK_cons {l : List (Step m n)} (x : Step m n)
    (hat : ∀ w f, x = .star w f → At w f) (h : StarOK l) : StarOK (x :: l) := by
  intro newer w e older hl
  rcases List.cons_eq_append_iff.1 hl with ⟨rfl, h2⟩ | ⟨a', rfl, h2⟩
  · exact hat w e (List.cons.inj h2).1.symm
  · exact h a' w e older h2

variable (Eset U : Finset (E m n)) (fam : List (Term m n))

/-- The invariant together with `CutReady`, kept outside commitment blocks. -/
def InvC (s : State m n) : Prop := Inv Eset U fam s ∧ CutReady Eset fam s

lemma inv_init : InvC Eset U fam (⟨∅, ∅, 0, [], []⟩ : State m n) := by
  refine ⟨⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro <;> intros <;> simp_all

lemma done_init : Done Eset fam ([] : List (Step m n)) := fun mid i older h => by simp at h

lemma ne_commit_of {x : Step m n} (hc : isCommit x = false) : ∀ f, x ≠ .commit f :=
  fun f h => by subst h; simp [isCommit] at hc

/-- Adding a non-commit, non-stage step that puts `e` in `P`. -/
lemma inv_addP {st : State m n} (x : Step m n) (e : E m n)
    (hlog : logP (x :: st.log) = insert e (logP st.log)) (hc : isCommit x = false)
    (hs : isStageStep x = false) (hat : ∀ w f, x = .star w f → At w f)
    (h : InvC Eset U fam st) (g : ℕ) (pr : List (Term m n)) :
    InvC Eset U fam ⟨insert e st.P, st.B, g, pr, x :: st.log⟩ := by
  obtain ⟨⟨hP, hB, hF, hC, hS, hV, hG, hA⟩, hcr⟩ := h
  refine ⟨⟨?_, hB, fresh_cons x (ne_commit_of hc) hF, closed_cons x hs hC, stageOK_cons x hs hS,
    covOK_cons x hc hV, segOK_noncommit x hc hP hcr hG, starOK_cons x hat hA⟩,
    cutReady_cons x hc hs rfl⟩
  show insert e st.P = logP (x :: st.log)
  rw [hlog, hP]

lemma inv_commit {st : State m n} {e : E m n} (he : e ∉ st.P) (hE : e ∈ Eset)
    (hlat : ∀ mid i suf, st.log = mid ++ .stage i :: suf →
      (∀ x ∈ mid, isStageStep x = false) → ∀ J, fam[i]? = some J → e ∈ covering Eset J)
    (h : Inv Eset U fam st) (g : ℕ) (pr : List (Term m n)) :
    Inv Eset U fam ⟨insert e st.P, st.B, g, pr, .commit e :: st.log⟩ := by
  obtain ⟨hP, hB, hF, hC, hS, hV, hG, hA⟩ := h
  refine ⟨?_, hB, fresh_commit (hP ▸ he) hE hF, closed_cons _ rfl hC, stageOK_cons _ rfl hS,
    covOK_commit hlat hV, segOK_commit e hG, starOK_cons _ (fun _ _ h => by cases h) hA⟩
  show insert e st.P = logP (Step.commit e :: st.log)
  simp [logP, hP]

lemma inv_absent {st : State m n} {e : E m n} (hE : e ∉ Eset) (h : InvC Eset U fam st) (g : ℕ)
    (pr : List (Term m n)) :
    InvC Eset U fam ⟨st.P, insert e st.B, g, pr, .absent e :: st.log⟩ := by
  obtain ⟨⟨hP, hB, hF, hC, hS, hV, hG, hA⟩, hcr⟩ := h
  refine ⟨⟨?_, ?_, fresh_cons _ (ne_commit_of rfl) hF, closed_cons _ rfl hC,
    stageOK_cons _ rfl hS, covOK_cons _ rfl hV, segOK_noncommit _ rfl hP hcr hG,
    starOK_cons _ (fun _ _ h => by cases h) hA⟩,
    cutReady_cons _ rfl rfl rfl⟩
  · show st.P = logP (Step.absent e :: st.log)
    simp [logP, hP]
  · intro f hf
    rcases mem_insert.1 hf with rfl | hf
    · exact hE
    · exact hB f hf

lemma inv_cut {st : State m n} (P B : Finset (E m n)) (h : InvC Eset U fam st) :
    InvC Eset U fam { st with log := .cut P B :: st.log } := by
  obtain ⟨⟨hP, hB, hF, hC, hS, hV, hG, hA⟩, hcr⟩ := h
  refine ⟨⟨?_, hB, fresh_cons _ (ne_commit_of rfl) hF, closed_cons _ rfl hC,
    stageOK_cons _ rfl hS, covOK_cons _ rfl hV, segOK_noncommit _ rfl hP hcr hG,
    starOK_cons _ (fun _ _ h => by cases h) hA⟩,
    cutReady_cons (st := st) _ rfl rfl rfl⟩
  show st.P = logP (Step.cut P B :: st.log)
  simp [logP, hP]

/-! ## The blocks -/

lemma commitSt_inv {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n), (∀ e ∈ es, e ∈ Eset) →
      (∀ mid i suf, st.log = mid ++ .stage i :: suf → (∀ x ∈ mid, isStageStep x = false) →
        ∀ J, fam[i]? = some J → ∀ e ∈ es, e ∈ covering Eset J) →
      Inv Eset U fam st →
      (∀ s, Rel st s → Inv Eset U fam s → (∀ e ∈ es, e ∈ s.P) → ∀ x ∈ K s, InvC Eset U fam x) →
      ∀ x ∈ commitSt es st K, InvC Eset U fam x
  | [], st, _, _, hI, h => h st (Rel.refl st) hI (by simp)
  | e :: es, st, hE, hlat, hI, h => by
    simp only [commitSt]
    split_ifs with he
    · refine commitSt_inv es st (fun f hf => hE f (List.mem_cons_of_mem _ hf))
        (fun mid i suf h1 h2 J hJ f hf => hlat mid i suf h1 h2 J hJ f (List.mem_cons_of_mem _ hf))
        hI fun s hs hIs hes => h s hs hIs ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs.P he
      · exact hes f hf
    · have hI' := inv_commit Eset U fam he (hE e List.mem_cons_self)
        (fun mid i suf h1 h2 J hJ => hlat mid i suf h1 h2 J hJ e List.mem_cons_self)
        hI st.stage st.processed
      refine commitSt_inv es _ (fun f hf => hE f (List.mem_cons_of_mem _ hf)) ?_ hI'
        fun s hs hIs hes => h s ((Rel.step (.commit e) rfl _ _ _ _ (subset_insert _ _)
          Subset.rfl).trans hs) hIs ?_
      · intro mid i suf h1 h2 J hJ f hf
        rcases List.cons_eq_append_iff.1 h1 with ⟨rfl, h3⟩ | ⟨a', rfl, h3⟩
        · cases (List.cons.inj h3).1
        · exact hlat a' i suf h3 (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) J hJ f
            (List.mem_cons_of_mem _ hf)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hs.P (mem_insert_self _ _)
        · exact hes f hf

variable (k : ℕ)

lemma starBlockSt_inv (isSat : Bool) {K : State m n → StList m n} :
    ∀ (ws : List (Vtx m n)) (st : State m n), InvC Eset U fam st →
      (∀ s, Rel st s → InvC Eset U fam s → ∀ x ∈ K s, InvC Eset U fam x) →
      ∀ x ∈ starBlockSt Eset isSat ws st K, InvC Eset U fam x
  | [], st, hI, hK => hK st (Rel.refl st) hI
  | w :: ws, st, hI, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      have hs : isStageStep (if isSat then Step.sat w e else Step.star w e) = false := by
        cases isSat <;> rfl
      have hI' : At w e → InvC Eset U fam ⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ := fun hat =>
        inv_addP Eset U fam _ e (by cases isSat <;> simp [logP])
          (by cases isSat <;> rfl) hs (fun w' f h => by
            cases isSat <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact hat) hI _ _
      have hg : Rel st ⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ :=
        Rel.step _ hs _ _ _ _ (subset_insert _ _) Subset.rfl
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hx
          exact hx ▸ hI' h1.1
        · simp only [if_pos h1, if_neg h2] at hx
          exact starBlockSt_inv isSat ws _ (hI' h1.1) (fun s hs hIs => hK s (hg.trans hs) hIs) x hx
      · simp [if_neg h1] at hx
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_inv isSat ws st hI hK

lemma testBlockSt_inv {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n), InvC Eset U fam st →
      (∀ s, Rel st s → InvC Eset U fam s → (∀ e ∈ es, e ∈ s.P ∨ e ∈ s.B) →
        ∀ x ∈ K s, InvC Eset U fam x) →
      ∀ x ∈ testBlockSt Eset k es st K, InvC Eset U fam x
  | [], st, hI, hK => hK st (Rel.refl st) hI (by simp)
  | e :: es, st, hI, hK => by
    have hnext : ∀ st' : State m n, Rel st st' → InvC Eset U fam st' →
        (e ∈ st'.P ∨ e ∈ st'.B) →
        ∀ x ∈ (st' :: (if k ≤ st'.P.card then [] else
          testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)),
          InvC Eset U fam x := by
      intro st' h' hI' he' x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hI'
      · split_ifs at hx
        · simp at hx
        · have hg := h'.trans (Rel.step (st := st') (.cut st'.P st'.B) rfl st'.P st'.B st'.stage
            st'.processed Subset.rfl Subset.rfl)
          refine testBlockSt_inv es _ (inv_cut Eset U fam _ _ hI')
            (fun s hs hIs hes => hK s (hg.trans hs) hIs ?_) x hx
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · rcases he' with h | h
            · exact Or.inl (hs.P h)
            · exact Or.inr (hs.B h)
          · exact hes f hf
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]
      refine testBlockSt_inv es st hI fun s hs hIs hes => hK s hs hIs ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases c1 with h | h
        · exact Or.inl (hs.P h)
        · exact Or.inr (hs.B h)
      · exact hes f hf
    rw [if_neg c1]
    have hP' := inv_addP Eset U fam (st := st) (.force e) e (by simp [logP]) rfl rfl (fun _ _ h => by cases h) hI
      st.stage st.processed
    have hPr := inv_addP Eset U fam (st := st) (.present e) e (by simp [logP]) rfl rfl (fun _ _ h => by cases h) hI
      st.stage st.processed
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]
      exact hnext _ (Rel.step (.force e) rfl _ _ _ _ (subset_insert _ _) Subset.rfl) hP'
        (Or.inl (mem_insert_self _ _))
    rw [if_neg c2]
    have hA := inv_absent Eset U fam (st := st) c2 hI st.stage st.processed
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]
      exact hnext _ (Rel.step (.absent e) rfl _ _ _ _ Subset.rfl (subset_insert _ _)) hA
        (Or.inr (mem_insert_self _ _))
    rw [if_neg c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (Rel.step (.absent e) rfl _ _ _ _ Subset.rfl (subset_insert _ _)) hA
        (Or.inr (mem_insert_self _ _)) x hx
    · exact hnext _ (Rel.step (.present e) rfl _ _ _ _ (subset_insert _ _) Subset.rfl) hPr
        (Or.inl (mem_insert_self _ _)) x hx

lemma endBlockSt_inv {K : State m n → StList m n} (st : State m n) (hI : InvC Eset U fam st)
    (hK : ∀ s, Rel st s → InvC Eset U fam s → ∀ x ∈ K s, InvC Eset U fam x) :
    ∀ x ∈ endBlockSt k K st, InvC Eset U fam x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hI
  · split_ifs at hx
    · simp at hx
    · exact hK _ (Rel.step (.cut st.P st.B) rfl _ _ _ _ Subset.rfl Subset.rfl)
        (inv_cut Eset U fam _ _ hI) x hx

/-! ## The tree -/

/-- **Every snapshot of the stage tree keeps the invariant.** -/
theorem inv_treeSt (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n), InvC Eset U fam st0 → Done Eset fam st0.log →
      ∀ x ∈ treeSt Eset U k fam query sat fuel st0, InvC Eset U fam x
  | 0, st0, hI, _ => by intro x hx; simp [treeSt] at hx; subst hx; exact hI
  | fuel+1, st0, hI0, hD0 => by
    simp only [treeSt]
    refine starBlockSt_inv Eset U fam true _ st0 hI0 ?_
    intro sA hA hIA
    refine endBlockSt_inv Eset U fam k sA hIA ?_
    intro st hst hIst
    have hDst : Done Eset fam st.log := by
      obtain ⟨l1, e1, n1⟩ := hA.log
      obtain ⟨l2, e2, n2⟩ := hst.log
      rw [e2, e1, ← List.append_assoc]
      refine done_mono (fun x hx => ?_) hD0
      rcases List.mem_append.1 hx with hx | hx
      · exact n2 x hx
      · exact n1 x hx
    intro x hx
    try dsimp only at hx
    revert hx
    cases hc : candidate Eset U st fam 0 with
    | none => intro hx; simp at hx; subst hx; exact hIst
    | some q =>
      obtain ⟨i, J⟩ := q
      have hJi : fam[i]? = some J := by
        have := (TheoremP.Mobius.Leaves.cand_some Eset U st fam 0 i J hc).2.1
        simpa using this
      intro hx
      try dsimp only at hx
      set stS : State m n := { st with log := .stage i :: st.log } with hstS
      obtain ⟨⟨hP, hB, hF, hC, hS, hV, hG, hA⟩, hcr⟩ := hIst
      have hIS : Inv Eset U fam stS := by
        refine ⟨?_, hB, fresh_cons _ (ne_commit_of rfl) hF, closed_stage i hDst hC,
          stageOK_stage i ⟨J, fun st' h => ?_⟩ hS, covOK_cons _ rfl hV,
          segOK_noncommit _ rfl hP hcr hG, starOK_cons _ (fun _ _ h => by cases h) hA⟩
        · show st.P = logP (Step.stage i :: st.log)
          simp [logP, hP]
        · rw [candidate_congr Eset U (h.trans hP.symm)]; exact hc
      refine commitSt_inv Eset U fam _ stS (fun e he => (mem_filter.1 (mem_toList.1 he)).1)
        ?_ hIS (fun s1 g1 hI1 hcov1 => ?_) x hx
      · intro mid i' suf h1 h2 J' hJ' e he
        rcases List.cons_eq_append_iff.1 h1 with ⟨rfl, h3⟩ | ⟨a', rfl, -⟩
        · obtain ⟨h4, -⟩ := List.cons.inj h3
          cases h4
          rw [hJi] at hJ'; cases hJ'
          exact mem_toList.1 he
        · simp [isStageStep] at h2
      -- after the commitment block: `CutReady`
      have hcr1 : CutReady Eset fam s1 := by
        intro pre i' suf hl hall J' hJ'
        obtain ⟨new, e1, n1⟩ := g1.log
        have hpre : NoStage pre := fun y hy => by
          have := hall y hy
          cases y <;> simp_all [isCommit, isStageStep]
        rw [e1] at hl
        obtain ⟨mid', h5, h6⟩ := split_noStage hpre hl.symm
        cases mid' with
        | nil =>
          obtain ⟨h7, -⟩ := List.cons.inj h6
          cases h7
          rw [hJi] at hJ'; cases hJ'
          exact fun e he => hcov1 e (mem_toList.2 he)
        | cons y mid'' =>
          obtain ⟨rfl, -⟩ := List.cons.inj h6
          have := n1 (.stage i') (by rw [h5]; simp)
          simp [isStageStep] at this
      have hIC1 : InvC Eset U fam s1 := ⟨hI1, hcr1⟩
      refine endBlockSt_inv Eset U fam k s1 hIC1 ?_
      intro st1 h1 hI1'
      have g1' := g1.trans h1
      refine starBlockSt_inv Eset U fam false _ st1 hI1' ?_
      intro sS hS' hIS'
      have g2 := g1'.trans hS'
      refine endBlockSt_inv Eset U fam k sS hIS' ?_
      intro st2 h2 hI2
      have g3 := g2.trans h2
      refine testBlockSt_inv Eset U fam k _ st2 hI2 ?_
      intro sT hT hIT hcovT
      have g4 := g3.trans hT
      refine endBlockSt_inv Eset U fam k sT hIT ?_
      intro st3 h3 hI3
      have g5 := g4.trans h3
      intro y hy
      try dsimp only at hy
      split_ifs at hy with hdec
      · simp at hy; subst hy; exact hI3
      · refine inv_treeSt query sat fuel
          { st3 with stage := st3.stage + 1, processed := J :: st3.processed } hI3 ?_ y hy
        show Done Eset fam st3.log
        obtain ⟨new, e5, n5⟩ := g5.log
        rw [e5]
        refine done_extend n5 hDst fun J' hJ' e he hE => ?_
        rw [hJi] at hJ'
        cases hJ'
        rw [← e5, ← hI3.1.1]
        have hcov : e ∈ sT.P ∨ e ∈ sT.B := hcovT e (mem_toList.2 he)
        rcases hcov with h | h
        · exact h3.P h
        · exact absurd hE (hIT.1.2.1 e h)

/-! ## The tree fact and the stage facts -/

/-- **A later commitment is not in `C(J)`** (MS l. 98), for any log with the invariant. -/
theorem late_commit_not_in_C {s : State m n} (hI : Inv Eset U fam s)
    {newer mid mid2 old : List (Step m n)} {e : E m n} {i j : ℕ}
    (hl : s.log = newer ++ .commit e :: mid ++ .stage j :: mid2 ++ .stage i :: old)
    {J : Term m n} (hJ : fam[i]? = some J) : e ∉ J.C := by
  intro heC
  obtain ⟨-, -, hF, hC, -⟩ := hI
  have hf := hF newer e (mid ++ .stage j :: mid2 ++ .stage i :: old) (by rw [hl]; simp)
  have hd := hC (newer ++ .commit e :: mid) j (mid2 ++ .stage i :: old) (by rw [hl]; simp)
  have he := hd mid2 i old rfl J hJ e heC hf.2
  apply hf.1
  rw [show mid ++ Step.stage j :: mid2 ++ Step.stage i :: old =
    mid ++ (Step.stage j :: (mid2 ++ Step.stage i :: old)) by simp, logP_append]
  exact mem_union_right _ (by simpa [logP] using he)

lemma root_inv (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (fuel : ℕ) {s : State m n}
    (hs : s ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩) : InvC Eset U fam s :=
  inv_treeSt Eset U fam k query sat fuel _ (inv_init Eset U fam) (done_init Eset fam) s hs

/-- **The l. 98 tree fact on every snapshot of the root tree.** -/
theorem tree_fact (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (fuel : ℕ) {s : State m n}
    (hs : s ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩)
    {newer mid mid2 old : List (Step m n)} {e : E m n} {i j : ℕ}
    (hl : s.log = newer ++ .commit e :: mid ++ .stage j :: mid2 ++ .stage i :: old)
    {J : Term m n} (hJ : fam[i]? = some J) : e ∉ J.C :=
  late_commit_not_in_C Eset U fam (root_inv Eset U fam k query sat fuel hs).1 hl hJ

/-- **`Disjoint J.C Fc`** for any set of commitments logged after a later stage marker. -/
theorem tree_fact_disjoint (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (fuel : ℕ) {s : State m n}
    (hs : s ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩) {i : ℕ} {J : Term m n}
    (hJ : fam[i]? = some J) {Fc : Finset (E m n)}
    (hFc : ∀ e ∈ Fc, ∃ newer mid mid2 old j,
      s.log = newer ++ .commit e :: mid ++ .stage j :: mid2 ++ .stage i :: old) :
    Disjoint J.C Fc := by
  refine disjoint_right.2 fun e he heC => ?_
  obtain ⟨newer, mid, mid2, old, j, hl⟩ := hFc e he
  exact tree_fact Eset U fam k query sat fuel hs hl hJ heC

/-- **The stage's term is the candidate at the stage start.** -/
theorem stage_candidate {s : State m n} (hI : InvC Eset U fam s) {pre suf : List (Step m n)}
    {i : ℕ} (hl : s.log = pre ++ .stage i :: suf) :
    ∃ J, ∀ st : State m n, st.P = logP suf → candidate Eset U st fam 0 = some (i, J) :=
  hI.1.2.2.2.2.1 pre i suf hl

/-- **The covering edges of the stage's term are at the stage start or committed since.** -/
theorem stage_cover {s : State m n} (hI : InvC Eset U fam s) {pre suf : List (Step m n)}
    {i : ℕ} (hl : s.log = pre ++ .stage i :: suf) {J : Term m n} (hJ : fam[i]? = some J) :
    covering Eset J ⊆ logP suf ∪ cmts pre := by
  by_cases hc : ∃ y ∈ pre, isCommit y = false
  · exact hI.1.2.2.2.2.2.2.1 pre i suf hl hc J hJ
  · push Not at hc
    have hall : ∀ y ∈ pre, isCommit y = true := fun y hy => by simpa using hc y hy
    have h := hI.2 pre i suf hl hall J hJ
    rw [hI.1.1, hl, logP_append, logP_eq_cmts pre hall] at h
    refine h.trans ?_
    rw [union_comm]
    simp [logP]

/-- **The commitments since a stage avoid its `C`**, given that the stage's own covering edges
do (the literal structure: `C(J)` is the non-dense part). -/
theorem stage_cmts_disjoint {s : State m n} (hI : InvC Eset U fam s) {pre suf : List (Step m n)}
    {i : ℕ} (hl : s.log = pre ++ .stage i :: suf) {J : Term m n} (hJ : fam[i]? = some J)
    (hlit : Disjoint J.C (covering Eset J)) : Disjoint J.C (cmts pre) := by
  refine disjoint_right.2 fun e he heC => ?_
  obtain ⟨a, b, rfl⟩ := mem_cmts he
  rcases noStage_or b with hb | ⟨b1, j, b2, rfl⟩
  · have := hI.1.2.2.2.2.2.1 a e b i suf (by rw [hl]) hb J hJ
    exact disjoint_left.1 hlit heC this
  · exact late_commit_not_in_C Eset U fam hI.1 (newer := a) (mid := b1) (mid2 := b2) (old := suf)
      (j := j) (by rw [hl]; simp) hJ heC

/-- Commitments are `E` edges. -/
theorem cmts_sub_E {s : State m n} (hI : InvC Eset U fam s) {pre suf : List (Step m n)}
    (hl : s.log = pre ++ suf) : cmts pre ⊆ Eset := by
  intro e he
  obtain ⟨a, b, rfl⟩ := mem_cmts he
  exact (hI.1.2.2.1 a e (b ++ suf) (by rw [hl]; simp)).2

/-- **Every star center has its answer in `P`, at the center.** -/
theorem star_center {s : State m n} (hI : InvC Eset U fam s) {c : Vtx m n}
    (hc : c ∈ centersAux s.log.reverse) : ∃ f ∈ s.P, At c f := by
  have key : ∀ l : List (Step m n), c ∈ centersAux l → ∃ f, Step.star c f ∈ l := by
    intro l
    induction l with
    | nil => simp [centersAux]
    | cons y l ih =>
      intro h
      cases y with
      | star w f =>
        simp only [centersAux, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨f, List.mem_cons_self⟩
        · obtain ⟨f', hf'⟩ := ih h; exact ⟨f', List.mem_cons_of_mem _ hf'⟩
      | _ => obtain ⟨f', hf'⟩ := ih (by simpa [centersAux] using h); exact ⟨f', List.mem_cons_of_mem _ hf'⟩
  obtain ⟨f, hf⟩ := key _ hc
  rw [List.mem_reverse] at hf
  obtain ⟨a, b, hab⟩ := List.append_of_mem hf
  refine ⟨f, ?_, hI.1.2.2.2.2.2.2.2 a c f b hab⟩
  rw [hI.1.1, hab, logP_append]
  exact mem_union_right _ (by simp [logP])

end TheoremP.Mobius.Stage
