module

public import TheoremP.D9Fict

@[expose] public section

/-!
# The decoder state for the fictitious choices (H-fict, port item 2) — SUPERSEDED

**Superseded** by the third seat's `DState` (`D9DecoderState.lean`): one `(D₁, D₂)` slot per
pending center (each block's own stage) and labels of either side. Kept only for reference.
`SatRow` is **retired** (23 Dec): the slot bounds come from `D9SlotBound` under the
original-degree rule.

For a pair `(ρ, T)` the decoder places fictitious partners for a list of rows `todo` (the
dense / centre rows of the blocks of `T`, in the decoder's order), one at a time, on the
full board `E m n`.  A partner of row `v` is a label (column) `c`:

* **free in `ρ`** (`fictFr ρ`: no edge of `ρ` at `c`; `|Fr| ≥ n′` with `n′` the number of
  columns left free by `ρ`);
* **off the prior union** at `v` (`D₁`: `(v, c)` is in the union of the earlier diffuse
  parts; fewer than `n′/4` free such labels, by saturation);
* **off the current `C`** at `v` (`D₂`: `(v, c) ∈ C(J)`; fewer than `n′/4`, by saturation);
* **not used** by an earlier fictitious edge (`D₃ = used`; at most `n′/6` labels in all).

`fictState_card` instantiates the third Lean seat's `fict_card`: under those bounds for every
row of `todo` and `|todo| ≤ n′/6`, there are at least `(n′/3)^{|todo|}` transcripts.  With
`fict (ρ, T) := fictTranscripts ρ Uprior C todo` (`δ = List (Fin n)`) and `a = |todo|`
this is `hfict` of `DecoderCode` with `F = n′/3`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching

variable {m n : ℕ}

/-- The decoder's state while placing fictitious partners. -/
structure FictState (m n : ℕ) where
  /-- rows still to receive a fictitious partner -/
  todo : List (Fin m)
  /-- labels already taken by fictitious edges -/
  used : Finset (Fin n)

/-- Labels free in `ρ`. -/
def fictFr (ρ : Finset (E m n)) (_ : FictState m n) : Finset (Fin n) :=
  univ.filter fun c => ∀ e ∈ ρ, e.2 ≠ c

/-- Labels `c` with `(v, c) ∈ X`, `v` the current row. -/
def fictNbr (X : Finset (E m n)) (s : FictState m n) : Finset (Fin n) :=
  match s.todo with
  | [] => ∅
  | v :: _ => univ.filter fun c => (v, c) ∈ X

/-- Place the partner `c` of the current row (no change once no row is left). -/
def fictNext (s : FictState m n) (c : Fin n) : FictState m n :=
  if s.todo = [] then s else ⟨s.todo.tail, insert c s.used⟩

/-- The saturation bounds at row `v`.  **Retired** (23 Dec, referee's flag 2,
`audits/lean-agree-read.md`; lead's ruling): it reads the free board, where the text uses the
original-degree rule.  Use `D9SlotBound.slot_row` / `slot_col` (from `unsaturated_low`'s
argument on the good event) for the slots of `DState` / `s₀_inv`. -/
def SatRow (ρ Uprior C : Finset (E m n)) (n' : ℝ) (v : Fin m) : Prop :=
  (((fictFr ρ ⟨[], ∅⟩).filter fun c => (v, c) ∈ Uprior).card : ℝ) < n'/4 ∧
  (((fictFr ρ ⟨[], ∅⟩).filter fun c => (v, c) ∈ C).card : ℝ) < n'/4

/-- The invariant: every remaining row is saturated, and used plus remaining labels
are at most `n′/6`. -/
def FictInv (ρ Uprior C : Finset (E m n)) (n' : ℝ) (s : FictState m n) : Prop :=
  (∀ v ∈ s.todo, SatRow ρ Uprior C n' v) ∧ ((s.used.card + s.todo.length : ℕ) : ℝ) ≤ n'/6

lemma fictNbr_inter (ρ X : Finset (E m n)) (s : FictState m n) (v : Fin m) (l : List (Fin m))
    (hs : s.todo = v :: l) :
    fictFr ρ s ∩ fictNbr X s = (fictFr ρ ⟨[], ∅⟩).filter fun c => (v, c) ∈ X := by
  ext c
  simp [fictFr, fictNbr, hs]

/-- The fictitious transcripts of a pair. -/
def fictTranscripts (ρ Uprior C : Finset (E m n)) (todo : List (Fin m)) :
    Finset (List (Fin n)) :=
  transcripts (fun s => fictFr ρ s \ (fictNbr Uprior s ∪ fictNbr C s ∪ s.used)) fictNext
    todo.length ⟨todo, ∅⟩

/-- **H-fict for the decoder state**: at least `(n′/3)^{|todo|}` fictitious transcripts. -/
theorem fictState_card (ρ Uprior C : Finset (E m n)) (todo : List (Fin m)) {n' : ℝ}
    (hn : 0 < n') (hFr : n' ≤ ((fictFr ρ ⟨[], ∅⟩).card : ℝ))
    (hsat : ∀ v ∈ todo, SatRow ρ Uprior C n' v) (hlen : (todo.length : ℝ) ≤ n'/6) :
    (n'/3)^todo.length ≤ ((fictTranscripts ρ Uprior C todo).card : ℝ) := by
  refine fict_card (fun s => fictFr ρ s) (fictNbr Uprior) (fictNbr C) (fun s => s.used)
    fictNext hn.le (FictInv ρ Uprior C n') (fun s _ => hFr) ?_ ?_ ?_ ?_ todo.length ⟨todo, ∅⟩
    ⟨hsat, by simpa using hlen⟩
  · intro s hs
    rcases h : s.todo with _ | ⟨v, l⟩
    · simp [fictNbr, h]; positivity
    · rw [fictNbr_inter ρ Uprior s v l h]; exact (hs.1 v (by simp [h])).1
  · intro s hs
    rcases h : s.todo with _ | ⟨v, l⟩
    · simp [fictNbr, h]; positivity
    · rw [fictNbr_inter ρ C s v l h]; exact (hs.1 v (by simp [h])).2
  · intro s hs
    have := hs.2
    have h0 : (0:ℝ) ≤ s.todo.length := Nat.cast_nonneg _
    push_cast at this
    linarith
  · intro s c hs hc
    by_cases ht : s.todo = []
    · rw [fictNext, if_pos ht]; exact hs
    rw [fictNext, if_neg ht]
    refine ⟨fun v hv => hs.1 v (List.mem_of_mem_tail hv), ?_⟩
    have hcu : c ∉ s.used := fun h => (mem_sdiff.mp hc).2 (mem_union_right _ h)
    have h1 := hs.2
    obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil ht
    simp only [card_insert_of_notMem hcu, hl, List.tail_cons, List.length_cons] at h1 ⊢
    push_cast at h1 ⊢
    linarith

end TheoremP.Mobius.Deferred
