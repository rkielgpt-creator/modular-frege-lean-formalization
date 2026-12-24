module

public import TheoremP.D9ClassTape

@[expose] public section

/-!
# Physical placement of the chronological tape on TreeSide.ofLog

For a trace with the prescribed chronological center list, installing
the index stream in WordParamsX preserves every other field. Its physical
positions are exactly the tag-zero run, also under the repaired rest tags.
The reader gets the number of positions from the word itself.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {ι γ : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input γ (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX γ (n+b) n j N₂ L (21 * 2^141 * t)

def slotAt (ht : 0 < t) (xs : List (RegSlot t)) (i : ℕ) : RegSlot t :=
  xs[i]?.getD ⟨0,by positivity⟩

def install (ht : 0 < t) (W : Prm) (ds : Y → Feed m b t) (layout : Y → List Frm) : Prm :=
  { W with cidx := fun y i => slotAt ht (tape (ds y) ht (layout y) 0 0) i.val }

def readTape (ht : 0 < t) (w : SplitWord j N₂ L t) : List (RegSlot t) :=
  List.ofFn fun i : Fin (tagCount w.1 0) =>
    if hi : i.val < j then readStar ht w ⟨i,hi⟩ else ⟨0,by positivity⟩

def readDigits (ht : 0 < t) (w : SplitWord j N₂ L t) :=
  (readTape ht w).filterMap (earlyMark t)

section Physical
variable (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
local notation "S" => TreeSide.ofLog fam wlog used bit rest

theorem tagAt_star (y : Y) (i : Fin j)
    (hi : i.val < (logStars (wlog y.1.1 y.1.2).reverse).length) :
    tagAt S y i = 0 := by
  unfold tagAt
  simp only [TreeSide.ofLog,TreeSide.ofCState, Deferred.orderOf, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi,tagOf,ite_eq_left (List.getElem_mem hi)]

theorem physical_read (ht : 0 < t) (W : Prm) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (y : Y)
    (hlen : ((S).order y.1.1 y.1.2).length = j)
    (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (hc : (collect (layout y)).length = (centersAux (wlog y.1.1 y.1.2).reverse).length) :
    readTape ht (mkWordX S (install ht W ds layout) y) = tape (ds y) ht (layout y) 0 0 := by
  let wp := install ht W ds layout
  let w := mkWordX S wp y
  let xs := logStars (wlog y.1.1 y.1.2).reverse
  have hcnt : tagCount w.1 0 = xs.length := by
    exact (tagCount_tagAt S y hlen 0).trans
      (congrArg List.length (withTag_zero_ofLog fam wlog used bit rest y hr))
  have hsize : xs.length ≤ j := by
    rw [← hcnt]
    unfold tagCount
    simpa using card_le_univ (univ.filter fun i : Fin j => w.1 i = 0)
  have htape : (tape (ds y) ht (layout y) 0 0).length = xs.length := by
    rw [tape_length,hc,← logStars_length]
  change readTape ht w = _
  unfold readTape
  refine List.ext_getElem (by rw [List.length_ofFn,hcnt,htape]) ?_
  intro i hᵢ hᵢ'
  have hi : i < xs.length := htape ▸ hᵢ'
  have hij : i < j := hi.trans_le hsize
  rw [List.getElem_ofFn,dite_eq_left hij,readStar]
  rw [dite_eq_left (show w.1 ⟨i,hij⟩ = 0 from
    tagAt_star fam wlog used bit rest y ⟨i,hij⟩ hi)]
  change slotAt ht _ i = _
  simp only [slotAt,List.getElem?_eq_getElem hᵢ',Option.getD_some]

end Physical

/-- The early mark scan consumes all paid digits, in their original
chronological order. Digits are independent of the term and free board. -/
theorem readDigits_correct (ht : 0 < t) (w : SplitWord j N₂ L t)
    (d : Feed m b t) (fs : List Frm) (ho : Ordered fs)
    (hw : readTape ht w = tape d ht fs 0 0)
    (hm : d.marked ⊆ (collect fs).toFinset) :
    readDigits ht w = List.ofFn fun i : Fin d.marked.card => d.digit i := by
  have hcount : weight d fs = d.marked.card := by
    rw [weight_eq _ _ ho,inter_eq_left.mpr hm]
  rw [readDigits,hw,tape_scan,List.ofFn_congr hcount]
  simp

def decodeFrame (ht : 0 < t) (w : SplitWord j N₂ L t) (endData : TerminalBlock t)
    (o a z : ℕ) (src : ι) (Jt : ι → Finset (E (m+b) m)) (θ : ℝ)
    (pending : Finset Orig) : Option (Finset Orig × (Fin a → Fin 4)) :=
  let p := fun i : Fin (96*(a+z)) => popO Jt θ src i
  (splitDecode p a t z le_rfl
    ((fun i => slotAt ht (readTape ht w) (o+i.val)),tailRead endData z)).map
      fun u => (readCenters p pending u.2.1.1,u.2.2.2)

lemma tape_segment (ht : 0 < t) (d : Feed m b t) (pre fs : List Frm) (f : Frm) :
    (fun i : Fin f.cs.length =>
      slotAt ht (tape d ht (pre ++ f::fs) 0 0) ((collect pre).length+i.val)) =
    (pack d f ht (weight d pre) (collect pre).length).1 := by
  funext i
  rw [slotAt,tape_split,zero_add,zero_add,List.getElem?_append_right (by rw [tape_length]; omega),
    tape_length,Nat.add_sub_cancel_left,tape,List.getElem?_append_left (by rw [row_length]; omega)]
  let seq := (pack d f ht (weight d pre) (collect pre).length).1
  change ((List.ofFn seq)[i.val]?).getD _ = seq i
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn,
    Option.getD_some]

/-- The data recovered by the decoder include the entire center set and
the actual answer bits aligned with the chronological star list. -/
theorem decodeFrame_correct (ht : 0 < t) (w : SplitWord j N₂ L t)
    (d : Feed m b t) (pre fs : List Frm) (f : Frm) (ho : Ordered (pre ++ f::fs))
    (hw : readTape ht w = tape d ht (pre ++ f::fs) 0 0)
    (endData : TerminalBlock t) (hend : endData = spill d ht (pre ++ f::fs) 0 0)
    (pending : Finset Orig) (hin : pending ⊆ (collect (f::fs)).toFinset)
    (he : pending ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset) :
    decodeFrame ht w endData (collect pre).length f.cs.length f.z f.src Jt θ pending =
      some (f.cs.toFinset, fun i => d.bits ((collect pre).length+i.val)) := by
  unfold decodeFrame
  dsimp only
  rw [hw,hend,spill_split d f ht pre fs ho, zero_add, zero_add, spill_packet,
    tape_segment, Prod.mk.eta]
  change (splitDecode f.pops f.cs.length t f.z le_rfl
    (pack d f ht (weight d pre) (collect pre).length)).map
      (fun u => (readCenters f.pops pending u.2.1.1,u.2.2.2)) = _
  unfold pack
  rw [splitDecode_encode,Option.map_some]
  exact congrArg (fun v => some (v,fun i : Fin f.cs.length => d.bits ((collect pre).length+i.val)))
    (packet_centers d f ht fs (ordered_suffix _ _ ho) _ _ pending hin he)

end TheoremP.Mobius.Stage.ClassFrame
