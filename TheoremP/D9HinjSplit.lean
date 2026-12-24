module

public import TheoremP.D9Enc
public import TheoremP.D9Identify
public import TheoremP.D9Replay

@[expose] public section

/-!
# `hinj` split into the edge-step lemma (second seat) and `hsound` (dyadic seat)

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: statements
(definitions) plus the proofs marked below.

`h2_top` (`D9H2Top`) takes `hinj`: `enc` is injective on the inputs
`Inputs S Z = {((ρ, T), l) | (ρ, T) ∈ Z, l ∈ fictSet ρ T}`. The decoder reads the step list
`stepList S y` (`D9Steps`: the edges of `T` in order with their tags, then `base ρ`, then the
fictitious labels) back from `enc y = (ρ′, word)`, one step at a time (`hinj_of_steps`).

## The split

* **`EdgeBase` (second seat, the edge-step lemma).** A decoder `edec` recovers the edge
  steps and then the `base` step from `enc y` and the steps decoded so far: for every input
  `y` and every position `i ≤ |order|`, `edec (enc y) (take i) = some (stepList S y)[i]`.
* **`FictDecodable` (second seat).** Once `ρ` and `T` are decoded, the i-th fictitious label
  is the unique label `c` whose edge `pairEdge ws[i] c`, embedded by `ρ`, lies in `ρ′`.
  The proof is `fict_decode_vtx`.
* **`HSound` (dyadic seat).** At every stage of the witness path, every earlier term that
  passes the decoder's two-matching test `passE` (referee's fix, PR 897) is eligible. The stage is the entry `.stage i` of the log
  `wlog = pre ++ .stage i :: suf`, most recent first. The state at the stage start is replayed
  from `suf` (`stageState suf`: `P = logP suf`, `D9Replay`). The decoder's known matching at
  the stage is `stageD pre suf`: `P` after the stage's commitment block, i.e. `logP suf` plus
  the `commit` steps right after `.stage i`. `EdgeBase`'s proof uses `HSound` through
  `identify` (`D9Identify`).

`passE_of_eligible` is completeness at a stage (proved here). The stage's
candidate passes on `stageD` when its covering edges are committed and `C(J)` avoids them.
Intermediate stages end undecided, so `pass_of_decided` does not apply there.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {a c : ℕ}

/-- The state at the start of a stage, replayed from the log before it (`P` is what
`candidate` reads). -/
def stageState (suf : List (Step a c)) : State a c := ⟨logP suf, logB suf, 0, [], suf⟩

/-- The commitment steps right after a `.stage i` step, chronologically (`pre` is most recent
first, so these are the last entries of `pre`). -/
def commitSeg (pre : List (Step a c)) : List (Step a c) :=
  (pre.reverse.takeWhile fun s => match s with | .commit _ => true | _ => false).reverse

/-- **The decoder's known matching at a stage**: `P` after the stage's commitment block. -/
def stageD (pre suf : List (Step a c)) : Finset (E a c) := logP (commitSeg pre ++ suf)

/-- **The decoder's test, two matchings** (referee's fix, `audits/lean-decoder-pass.md`, PR 897;
MixedSwitching l. 104–106). `Pst` is `P` at the stage start, `seg` the stage's commitments.
* dense: every dense vertex of `J` is covered by an allowed edge of the dense matching
  `(Pst ∩ E ∩ U) ∪ seg` (only `E` edges that are not bit-zero, and the commitments);
* bit-zero: no edge of `Pst` in `E ∖ U` is allowed at a dense vertex of `J`;
* diffuse: `C(J)` avoids `Pst ∪ seg` (= `stageD`).
The single-matching `pass` (`D9Identify`) is superseded: a non-`E` star answer at `w` from an
earlier stage passes it for `H(J′) = {w}` without `J′` being eligible. -/
def passE (Eset U Pst seg : Finset (E a c)) (J : Term a c) : Prop :=
  TheoremP.Mobius.Deferred.DenseOK J.H J.A ((Pst ∩ Eset ∩ U) ∪ seg) ∧
  (∀ e ∈ Pst, e ∈ Eset → e ∉ U → ∀ w ∈ J.H, At w e → e ∉ J.A w) ∧
  TheoremP.Mobius.Deferred.DiffuseTest J.C (Pst ∪ seg)

/-- The stage's commitments, as a set. -/
def segSet (pre : List (Step a c)) : Finset (E a c) := logP (commitSeg pre)

lemma stageD_eq (pre suf : List (Step a c)) : stageD pre suf = logP suf ∪ segSet pre := by
  rw [stageD, logP_append, union_comm]; rfl

/-- **`HSound` (dyadic seat), restated with `passE`.** For the log `wlog` of the witness path
of a pair: at every stage, every earlier term passing `passE` (stage-start `P = logP suf`,
commitments `segSet pre`) is eligible at the stage's start. -/
def HSound (Eset U : Finset (E a c)) (family : List (Term a c)) (wlog : List (Step a c)) :
    Prop :=
  ∀ (pre suf : List (Step a c)) (i : ℕ) (J : Term a c),
    wlog = pre ++ Step.stage i :: suf →
    candidate Eset U (stageState suf) family 0 = some (i, J) →
    ∀ j < i, ∀ J', family[j]? = some J' → passE Eset U (logP suf) (segSet pre) J' →
      Eligible Eset U (stageState suf) J'

/-- **Completeness at a stage, for `passE`.** The candidate `J`, eligible at the stage start
`st`, passes when its covering `E` edges are committed (`covering ⊆ seg`), the commitments are
covering edges (`seg ⊆ covering`), and `C(J)` avoids the covering edges (the companion reader's
literal structure, a hypothesis). The dense part is Eligible.1, the bit-zero part is
Eligible.2, and the diffuse part is Eligible.3. -/
theorem passE_of_eligible {Eset U seg : Finset (E a c)} {st : State a c} {J : Term a c}
    (h : Eligible Eset U st J) (hcov : covering Eset J ⊆ seg) (hseg : seg ⊆ covering Eset J)
    (hC : Disjoint J.C (covering Eset J)) : passE Eset U st.P seg J :=
  ⟨fun w hw => by
    obtain ⟨e, he, h1, h2⟩ := h.1 w hw
    exact ⟨e, mem_union_right _ (hcov (mem_filter.2 ⟨he, w, hw, h1, h2⟩)), h1, h2⟩,
   fun e heP heE heU w hw h1 h2 =>
    h.2.1 e (mem_filter.2 ⟨heE, w, hw, h1, h2⟩) ⟨heP, heE, heU⟩,
   Finset.disjoint_union_right.2 ⟨h.2.2, Finset.disjoint_of_subset_right hseg hC⟩⟩

/-! ## `hrest`: tags off the star answers -/

/-- The committed edges of a log. -/
def logCommits : List (Step a c) → List (E a c)
  | [] => []
  | .commit e :: l => e :: logCommits l
  | _ :: l => logCommits l

/-- The saturation answers of a log. -/
def logSats : List (Step a c) → List (E a c)
  | [] => []
  | .sat _ e :: l => e :: logSats l
  | _ :: l => logSats l

/-- **The tags off the star answers** (`D9Words`): `1` for a committed edge (new commitment),
`2` for a saturation answer (exceptional), `3` for the rest (residual), with the seed bit. -/
def tagRestOf (log : List (Step a c)) (bit : E a c → Bool) (e : E a c) : Fin 4 × Bool :=
  if e ∈ logCommits log then (1, bit e) else if e ∈ logSats log then (2, bit e) else (3, bit e)

/-- **`hrest`** of `h2_top` for `tagRestOf`. -/
theorem hrest_tagRestOf (log : List (Step a c)) (bit : E a c → Bool) (e : E a c) :
    (tagRestOf log bit e).1 ≠ 0 := by
  unfold tagRestOf; split_ifs <;> simp

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {γ W : Type} {a c M N : ℕ}

/-- **`EdgeBase` (second seat, the edge-step lemma).** -/
def EdgeBase [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∃ edec : Finset (E M N) × W → List (DStep γ a c (Vtx a c)) → Option (DStep γ a c (Vtx a c)),
    ∀ y ∈ Inputs S Z, ∀ i (hi : i ≤ (S.order y.1.1 y.1.2).length),
      edec (enc Dt S y) ((stepList S y).take i) =
        some ((stepList S y)[i]'(by simp [stepList]; omega))

/-- The fictitious edge of label `c` at slot `i`, embedded by `ρ`, is in `ρ′`. -/
def FictHit (Dt : EncData γ a c M N W) (ρ : γ) (T : Finset (E a c)) (ρ' : Finset (E M N))
    (i : ℕ) (lab : Vtx a c) : Prop :=
  ∃ w e, (Dt.centers ρ T)[i]? = some w ∧ pairEdge w lab = some e ∧ Dt.emb ρ e ∈ ρ'

/-- **`FictDecodable` (second seat).** The i-th label is the only one that hits `ρ′`. -/
def FictDecodable [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∀ y ∈ Inputs S Z, ∀ i (hi : i < y.2.length), ∀ lab,
    FictHit Dt y.1.1 y.1.2 (enc Dt S y).1 i lab ↔ lab = y.2[i]

/-! ## The reduction: `EdgeBase` + `FictDecodable` ⇒ `hinj` -/

section Reduction
variable [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))

/-- The edge-step part of the step list. -/
lemma stepList_eq (y : Input γ a c (Vtx a c)) :
    stepList S y = ((S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
      [DStep.base y.1.1]) ++ y.2.map DStep.fict := rfl

lemma take_edges (y : Input γ a c (Vtx a c)) {i : ℕ} (hi : i ≤ (S.order y.1.1 y.1.2).length) :
    ((stepList S y).take i).filterMap DStep.baseOf = [] := by
  rw [stepList_eq, List.append_assoc, List.take_append_of_le_length (by simpa using hi)]
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hs)
  rfl

lemma take_ficts (y : Input γ a c (Vtx a c)) (k : ℕ) :
    (stepList S y).take ((S.order y.1.1 y.1.2).length + 1 + k) =
      ((S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
        [DStep.base y.1.1]) ++ (y.2.take k).map DStep.fict := by
  rw [stepList_eq, List.take_append, List.take_of_length_le (by simp)]
  simp [List.map_take]

lemma fm_fict_base (l : List (Vtx a c)) :
    (l.map (DStep.fict (γ := γ) (a := a) (c := c))).filterMap DStep.baseOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.baseOf] using ih
lemma fm_fict_edge (l : List (Vtx a c)) :
    (l.map (DStep.fict (γ := γ) (a := a) (c := c))).filterMap DStep.edgeOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.edgeOf] using ih
lemma fm_fict_fict (l : List (Vtx a c)) :
    (l.map (DStep.fict (γ := γ) (a := a) (c := c))).filterMap DStep.fictOf = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.fictOf] using ih
lemma fm_edge_base (l : List (E a c)) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStep.edge e (t e) : DStep γ a c (Vtx a c))).filterMap DStep.baseOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.baseOf] using ih
lemma fm_edge_edge (l : List (E a c)) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStep.edge e (t e) : DStep γ a c (Vtx a c))).filterMap DStep.edgeOf = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.edgeOf] using ih
lemma fm_edge_fict (l : List (E a c)) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStep.edge e (t e) : DStep γ a c (Vtx a c))).filterMap DStep.fictOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStep.fictOf] using ih

/-- The decoder: `edec` until `base`, then the fictitious labels by `FictHit`. -/
def fullDec (edec : Finset (E M N) × W → List (DStep γ a c (Vtx a c)) →
      Option (DStep γ a c (Vtx a c))) (flen : γ → Finset (E a c) → ℕ)
    (o : Finset (E M N) × W) (pre : List (DStep γ a c (Vtx a c))) :
    Option (DStep γ a c (Vtx a c)) :=
  match (pre.filterMap DStep.baseOf).head? with
  | none => edec o pre
  | some ρ =>
    let T := (pre.filterMap DStep.edgeOf).toFinset
    let k := (pre.filterMap DStep.fictOf).length
    if k < flen ρ T then
      if h : ∃ lab, FictHit Dt ρ T o.1 k lab then some (DStep.fict h.choose) else none
    else none

/-- **`hinj` from the second seat's two statements.** -/
theorem hinj_of_split (Z : Set (Σ _ : γ, Finset (E a c))) (hO : S.OrderOK Z)
    (flen : γ → Finset (E a c) → ℕ)
    (hlen : ∀ y ∈ Inputs S Z, y.2.length = flen y.1.1 y.1.2)
    (hE : EdgeBase Dt S Z) (hF : FictDecodable Dt S Z) :
    Set.InjOn (enc Dt S) (Inputs S Z) := by
  obtain ⟨edec, hed⟩ := hE
  have key : ∀ y ∈ Inputs S Z, ∀ k, k ≤ y.2.length →
      fullDec Dt edec flen (enc Dt S y)
        ((stepList S y).take ((S.order y.1.1 y.1.2).length + 1 + k)) =
      if hk : k < y.2.length then some (DStep.fict y.2[k]) else none := by
    intro y hy k hk
    rw [take_ficts]
    have hb : (((S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
        [DStep.base y.1.1]) ++ (y.2.take k).map DStep.fict).filterMap DStep.baseOf = [y.1.1] := by
      rw [List.filterMap_append, List.filterMap_append, fm_edge_base, fm_fict_base]; rfl
    have he : ((((S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
        [DStep.base y.1.1]) ++ (y.2.take k).map DStep.fict).filterMap DStep.edgeOf).toFinset =
        y.1.2 := by
      rw [List.filterMap_append, List.filterMap_append, fm_edge_edge, fm_fict_edge]
      have := hO _ hy.1
      simpa [DStep.edgeOf, List.filterMap_cons] using this
    have hf : ((((S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
        [DStep.base y.1.1]) ++ (y.2.take k).map DStep.fict).filterMap DStep.fictOf).length = k := by
      rw [List.filterMap_append, List.filterMap_append, fm_edge_fict, fm_fict_fict]
      simp [DStep.fictOf, List.filterMap_cons]; omega
    unfold fullDec
    rw [hb]
    simp only [List.head?_cons]
    rw [he, hf, ← hlen y hy]
    by_cases hk' : k < y.2.length
    · have hex : ∃ lab, FictHit Dt y.1.1 y.1.2 (enc Dt S y).1 k lab :=
        ⟨_, (hF y hy k hk' _).2 rfl⟩
      rw [dif_pos hk', if_pos hk', dif_pos hex]
      rw [(hF y hy k hk' _).1 hex.choose_spec]
    · rw [dif_neg hk', if_neg hk']
  refine hinj_of_steps' S Z hO (enc Dt S) (fullDec Dt edec flen) ?_ ?_
  · intro y hy i hi
    by_cases hie : i ≤ (S.order y.1.1 y.1.2).length
    · unfold fullDec
      rw [take_edges S y hie]
      exact hed y hy i hie
    · obtain ⟨k, rfl⟩ : ∃ k, i = (S.order y.1.1 y.1.2).length + 1 + k :=
        ⟨i - (S.order y.1.1 y.1.2).length - 1, by omega⟩
      have hlt : k < y.2.length := by simp [stepList] at hi; omega
      rw [key y hy k hlt.le, dif_pos hlt]
      congr 1
      simp only [stepList_eq]
      rw [List.getElem_append_right (by simp)]
      simp
  · intro y hy
    have h := key y hy y.2.length le_rfl
    rw [dif_neg (lt_irrefl _)] at h
    rw [← h]
    congr 1
    rw [List.take_of_length_le (by simp [stepList]; omega)]

end Reduction

end TheoremP.Mobius.Deferred
