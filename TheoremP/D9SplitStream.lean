module

public import TheoremP.D9SplitReplay
public import TheoremP.D9SplitWord

@[expose] public section

/-!
# Reading split codes from WordX

Private proof-complexity project, H10. The word reader gets the control
bits independently of the stage and can scan mark digits by absolute
position. When a stage identifies the populations, it reads the block
in its region of tag-0 slots. A terminal interruption is signaled
independently by the fifth bit stream.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Matching Classical

theorem StarSegment.terminalLength {m n t : ℕ} {ws : List (Vtx m n)}
    {st y : State m n} {l : List (Step m n)} (h : StarSegment ws st y l)
    (hlen : ws.length ≤ 100 * t) : l.length < 100*t + 1 := by
  have hsub : (centersAux l).toFinset ⊆ ws.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (h.fresh w (List.mem_toFinset.mp hw)).1
  have hc := (card_le_card hsub).trans ((List.toFinset_card_le ws).trans hlen)
  rw [List.toFinset_card_of_nodup h.distinct, h.length] at hc
  exact Nat.lt_succ_of_le hc

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Deferred
open Finset Matching Classical TheoremP.Mobius.BlockCode

variable {α γ : Type} [Fintype α] [DecidableEq α] {m n t j N₂ L B a : ℕ}

abbrev SplitWord (j N₂ L t : ℕ) := WordX j N₂ L (21 * 2^141 * t)

/-- Marks can be read before the decoder knows the population. -/
def scanMark (w : SplitWord j N₂ L t) (i : Fin j) : Option (MarkDigit t) :=
  if h : w.1 i = 0 then earlyMark t (w.2.2.2 ⟨i, Or.inl h⟩) else none

def readStar (ht : 0 < t) (w : SplitWord j N₂ L t) (i : Fin j) : RegSlot t :=
  if h : w.1 i = 0 then w.2.2.2 ⟨i, Or.inl h⟩ else ⟨0, by positivity⟩

/-- Positions assigned to the block of a given start and length. -/
def splitPos (s : ℕ) (hs : s+a ≤ j) (i : Fin a) : Fin j := ⟨s+i,by omega⟩

def readSlice (ht : 0 < t) (w : SplitWord j N₂ L t) (s : ℕ) (hs : s+a ≤ j) :
    Fin a → RegSlot t := fun i => readStar ht w (splitPos s hs i)

variable (S : TreeSide γ m n (Vtx m n)) (Wp : WordParamsX γ m n j N₂ L (21 * 2^141 * t))
    (y : Input γ m n (Vtx m n)) (ht : 0 < t)

lemma scanMark_mkWordX (i : Fin j) (h : tagAt S y i = 0) :
    scanMark (mkWordX S Wp y) i = earlyMark t (Wp.cidx y i) := by
  unfold scanMark
  exact dite_eq_left (show (mkWordX S Wp y).1 i = 0 from h)

lemma readSlice_mkWordX (s : ℕ) (hs : s+a ≤ j)
    (hstar : ∀ i : Fin a, tagAt S y (splitPos s hs i) = 0) :
    readSlice ht (mkWordX S Wp y) s hs = fun i => Wp.cidx y (splitPos s hs i) := by
  funext i
  unfold readSlice readStar
  rw [dite_eq_left (show (mkWordX S Wp y).1 (splitPos s hs i) = 0 from hstar i)]
  rfl

theorem splitMark_mkWordX (s : ℕ) (hs : s+a ≤ j)
    (pop : Fin B → Finset α) (z : ℕ) (hB : B ≤ 96*(a+z)) (d : SplitData pop a t z)
    (i : Fin a) (hstar : tagAt S y (splitPos s hs i) = 0)
    (hc : Wp.cidx y (splitPos s hs i) = (splitEncode pop a t z hB d).1 i) :
    scanMark (mkWordX S Wp y) (splitPos s hs i) =
      if hi : i ∈ d.1 then some (d.2.2.1 ⟨i,hi⟩) else none := by
  rw [scanMark_mkWordX _ _ _ _ hstar, hc]
  exact split_read_mark _ _ _ _ _ _ _

theorem splitComplete_mkWordX (s : ℕ) (hs : s+a ≤ j)
    (pop : Fin B → Finset α) (hB : B ≤ 96*(a+0)) (d : SplitData pop a t 0)
    (hstar : ∀ i : Fin a, tagAt S y (splitPos s hs i) = 0)
    (hc : ∀ i : Fin a, Wp.cidx y (splitPos s hs i) = (splitEncode pop a t 0 hB d).1 i) :
    splitDecode pop a t 0 hB (readSlice ht (mkWordX S Wp y) s hs, Fin.elim0) = some d := by
  have hp : (Fin.elim0 : Fin 0 → PackDigit) = (splitEncode pop a t 0 hB d).2 :=
    funext fun i => Fin.elim0 i
  rw [readSlice_mkWordX _ _ _ _ _ _ hstar, funext hc, hp, Prod.mk.eta]
  exact splitDecode_encode _ _ _ _ _ _

def terminalPayload (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t) :
    Fin (50*t) → PackDigit := ((readTerminal ht hj w).map Prod.snd).getD (fun _ => 0)

theorem splitTerminal_mkWordX (hj : 2^20*t ≤ j) (s : ℕ) (hs : s+a ≤ j)
    (pop : Fin B → Finset α) (hB : B ≤ 96*(a+50*t)) (d : SplitData pop a t (50*t))
    (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length = j)
    (meta4 : Input γ m n (Vtx m n) → Fin j → Fin 16)
    (extra : Input γ m n (Vtx m n) → TerminalBlock t) (ha : a < 100*t+1)
    (hspill : extra y = some (⟨a,ha⟩,(splitEncode pop a t (50*t) hB d).2))
    (hstar : ∀ i : Fin a, tagAt S y (splitPos s hs i) = 0)
    (hc : ∀ i : Fin a, Wp.cidx y (splitPos s hs i) = (splitEncode pop a t (50*t) hB d).1 i) :
    let w := mkWordX S (withTerminal S Wp ht hj meta4 extra) y
    splitDecode pop a t (50*t) hB (readSlice ht w s hs, terminalPayload ht hj w) = some d := by
  dsimp only
  have hp : terminalPayload ht hj (mkWordX S (withTerminal S Wp ht hj meta4 extra) y) =
      (splitEncode pop a t (50*t) hB d).2 := by
    unfold terminalPayload
    rw [readTerminal_correct S Wp ht hj meta4 extra y hnd hlen,hspill]
    rfl
  rw [readSlice_mkWordX _ _ _ _ _ _ hstar, hp]
  change splitDecode _ _ _ _ _ ((fun i => Wp.cidx y (splitPos s hs i)), _) = _
  rw [funext hc, Prod.mk.eta]
  exact splitDecode_encode _ _ _ _ _ _

end TheoremP.Mobius.Deferred
