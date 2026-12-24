module

public import TheoremP.D9ClassTrace

@[expose] public section

/-!
# A global split-slot stream

A frame pays one digit for every one of its marked centers. The digits
placed there are the next entries of the chronological mark list. Their
order is independent of the blocks in which their true centers occur.
The first pass recovers the entire mark list, with no stage data. The
second pass uses just the original population index and pending marks.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t

structure Feed (m b t : ℕ) where
  marked : Finset (Vtx (m+b) m)
  digit : ℕ → MarkDigit t
  bits : ℕ → Fin 4

variable (d : Feed m b t) (f : ClassFrame Jt θ t)

def cost := (d.marked ∩ f.cs.toFinset).card
lemma cost_le : cost d f ≤ f.cs.length := by
  rw [← List.toFinset_card_of_nodup f.nd]
  exact card_le_card inter_subset_right

def mask : Finset (Fin f.cs.length) := univ.map (Fin.castLEEmb (cost_le d f))

lemma mask_card : (mask d f).card = cost d f := by simp [mask]

lemma in_mask (i : Fin f.cs.length) : i ∈ mask d f ↔ i.val < cost d f := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact j.isLt
  · intro h; exact mem_map.mpr ⟨⟨i,h⟩,mem_univ _,rfl⟩

variable (ht : 0 < t)

/-- The frame pays for the unmarked center subset in its own populations. -/
def packet (ht : 0 < t) (r o : ℕ) : SplitData f.pops f.cs.length t f.z := by
  have hs : (f.cs.toFinset \ d.marked).card = f.cs.length - (mask d f).card := by
    rw [card_sdiff, List.toFinset_card_of_nodup f.nd, mask_card]; rfl
  have hc := centerField_mem Jt θ f.src f.F t (f.cs.length + f.z) (96*(f.cs.length+f.z))
    (f.cs.toFinset \ d.marked) (fun w hw => mem_biUnion.mp (f.selected (mem_sdiff.mp hw).1))
    (sel_total Jt θ f.src f.F t _ _ ht f.budget)
  rw [hs] at hc
  exact ⟨mask d f, ⟨_,hc⟩, fun i => d.digit (r+i.1.val), fun i => d.bits (o+i.val)⟩

def pack (ht : 0 < t) (r o : ℕ) := splitEncode f.pops f.cs.length t f.z le_rfl (packet d f ht r o)
def row (ht : 0 < t) (r o : ℕ) := List.ofFn (pack d f ht r o).1

lemma row_length (r o : ℕ) : (row d f ht r o).length = f.cs.length := List.length_ofFn

lemma row_digit (r o : ℕ) (i : Fin f.cs.length) :
    earlyMark t ((pack d f ht r o).1 i) =
      if i.val < cost d f then some (d.digit (r+i.val)) else none := by
  unfold pack
  rw [split_read_mark]
  change (if _ : i ∈ mask d f then some (d.digit (r+i.val)) else none) = _
  simp only [in_mask, dite_eq_ite]

lemma row_scan (r o : ℕ) :
    (row d f ht r o).filterMap (earlyMark t) = List.ofFn fun i : Fin (cost d f) => d.digit (r+i) := by
  let a := cost d f
  have he := (Nat.add_sub_of_le (cost_le d f)).symm
  rw [row, List.ofFn_congr he, List.ofFn_add, List.filterMap_append]
  have hnil : (List.ofFn fun i : Fin (f.cs.length - cost d f) =>
      (pack d f ht r o).1 (Fin.cast he.symm (Fin.natAdd a i))).filterMap (earlyMark t) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [row_digit,ite_eq_right]
    exact Nat.not_lt.mpr (Nat.le_add_right a i)
  rw [hnil,List.append_nil,List.ofFn_eq_map,List.filterMap_map]
  have heq : (earlyMark t ∘ fun i : Fin (cost d f) =>
      (pack d f ht r o).1 (Fin.cast he.symm (Fin.castLE (Nat.le_add_right _ _) i))) =
      some ∘ fun i => d.digit (r+i.val) := by
    funext i
    simp only [Function.comp_apply,row_digit]
    exact ite_eq_left i.isLt
  rw [heq,List.filterMap_eq_map,List.ofFn_eq_map]

def weight (fs : List Frm) := (fs.map (cost d)).sum

def tape (ht : 0 < t) : List Frm → ℕ → ℕ → List (RegSlot t)
  | [],_,_ => []
  | g :: gs,r,o => row d g ht r o ++ tape ht gs (r+cost d g) (o+g.cs.length)

lemma tape_length (fs : List Frm) (r o : ℕ) :
    (tape d ht fs r o).length = (collect fs).length := by
  induction fs generalizing r o with
  | nil => rfl
  | cons g gs ih =>
    rw [tape,List.length_append,row_length,ih]; exact (List.length_append).symm

lemma weight_eq (fs : List Frm) (ho : Ordered fs) :
    weight d fs = (d.marked ∩ (collect fs).toFinset).card := by
  induction fs with
  | nil => simp [collect,weight]
  | cons g gs ih =>
    obtain ⟨_,hl,ho⟩ := ho
    change cost d g + weight d gs = (d.marked ∩ (g.cs ++ collect gs).toFinset).card
    rw [ih ho,List.toFinset_append,inter_union_distrib_left,card_union_of_disjoint]
    · rfl
    · exact Finset.disjoint_left.mpr fun w hw hw' =>
        hl w (List.mem_toFinset.mp (mem_inter.mp hw').2) (g.selected (mem_inter.mp hw).2)

theorem tape_scan (fs : List Frm) (r o : ℕ) :
    (tape d ht fs r o).filterMap (earlyMark t) =
      List.ofFn fun i : Fin (weight d fs) => d.digit (r+i) := by
  induction fs generalizing r o with
  | nil => simp [tape,weight]
  | cons g gs ih =>
    rw [tape,List.filterMap_append,row_scan,ih]
    change _ = List.ofFn fun i : Fin (cost d g + weight d gs) => d.digit (r+i)
    rw [List.ofFn_add]
    simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

def extendPack (z : ℕ) (g : Fin z → PackDigit) : Fin (50*t) → PackDigit :=
  fun i => if h : i.val < z then g ⟨i,h⟩ else 0

def spill (ht : 0 < t) : List Frm → ℕ → ℕ → TerminalBlock t
  | [],_,_ => none
  | g :: gs,r,o => if g.z = 0 then spill ht gs (r+cost d g) (o+g.cs.length)
      else some (⟨g.cs.length,Nat.lt_succ_of_le g.size⟩,extendPack g.z (pack d g ht r o).2)

def tailRead (v : TerminalBlock t) (z : ℕ) (i : Fin z) : PackDigit :=
  if h : i.val < 50*t then (v.map Prod.snd).getD (fun _ => 0) ⟨i,h⟩ else 0

lemma spill_packet (fs : List Frm) (r o : ℕ) :
    tailRead (spill d ht (f::fs) r o) f.z = (pack d f ht r o).2 := by
  funext i
  have hi := i.isLt
  have hn : f.z ≠ 0 := by omega
  have he := f.kind.resolve_left hn
  rw [spill,ite_eq_right hn,tailRead,dite_eq_left (show i.val < 50*t by omega)]
  simp only [Option.map_some, Option.getD_some,extendPack,dite_eq_left hi]

lemma tape_split (pre fs : List Frm) (r o : ℕ) :
    tape d ht (pre ++ fs) r o = tape d ht pre r o ++
      tape d ht fs (r+weight d pre) (o+(collect pre).length) := by
  induction pre generalizing r o with
  | nil => simp [tape,weight,collect]
  | cons g gs ih =>
    rw [List.cons_append,tape,ih,tape,List.append_assoc]
    simp [weight,collect,Nat.add_assoc]

lemma spill_split (pre fs : List Frm) (ho : Ordered (pre ++ f::fs)) (r o : ℕ) :
    spill d ht (pre ++ f::fs) r o =
      spill d ht (f::fs) (r+weight d pre) (o+(collect pre).length) := by
  induction pre generalizing r o with
  | nil => simp [weight,collect]
  | cons g gs ih =>
    obtain ⟨hk,_,ho⟩ := ho
    have hz : g.z = 0 := hk.resolve_right (by simp)
    rw [List.cons_append,spill,ite_eq_left hz,ih ho]
    simp [weight,collect,Nat.add_assoc]

lemma ordered_suffix (pre fs : List Frm) (ho : Ordered (pre ++ fs)) : Ordered fs := by
  induction pre with
  | nil => exact ho
  | cons g gs ih => exact ih ho.2.2

/-- Pending marks from later blocks are removed by intersecting with
the recorded classes. No ordering assumption on the marked centers. -/
lemma packet_centers (fs : List Frm) (ho : Ordered (f::fs)) (r o : ℕ)
    (pending : Finset Orig) (hin : pending ⊆ (collect (f::fs)).toFinset)
    (he : pending ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset) :
    readCenters f.pops pending (packet d f ht r o).2.1.1 = f.cs.toFinset := by
  have hp : pending ∩ f.picked = pending ∩ f.cs.toFinset := by
    refine Subset.antisymm ?_ (inter_subset_inter_left f.selected)
    intro w hw
    obtain ⟨hm,hs⟩ := mem_inter.mp hw
    rcases List.mem_append.mp (show w ∈ f.cs ++ collect fs from List.mem_toFinset.mp (hin hm))
      with h | h
    · exact mem_inter.mpr ⟨hm,List.mem_toFinset.mpr h⟩
    · exact (ho.2.1 w h hs).elim
  change pending ∩ f.picked ∪ f.sel.biUnion
    (fun i => if i ∈ f.sel then (f.cs.toFinset \ d.marked) ∩ f.pops i else ∅) = f.cs.toFinset
  rw [hp,he]
  ext w
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact (mem_inter.mp h).2
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    rw [ite_eq_left hi] at h
    exact (mem_sdiff.mp (mem_inter.mp h).1).1
  · intro h
    by_cases hw : w ∈ d.marked
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,h⟩)
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp (f.selected h)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,by
      rw [ite_eq_left (show i ∈ f.sel from hi)]; exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,hw⟩,hp⟩⟩)

end TheoremP.Mobius.Stage.ClassFrame
