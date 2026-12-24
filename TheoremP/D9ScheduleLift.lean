module

public import TheoremP.D9Schedule

@[expose] public section

/-!
# Adding the mark-count schedule to an installed split word

The number of star positions is determined by the tag pattern itself.
Only those positions use an enlarged slot code. The class tape already
occupies the image of slotMap, leaving one base-five digit per star.
The inverse returns the entire pre-upgrade word, with precisely the old
metadata and tape, as well as the schedule. This lets the existing
readers operate unchanged. All tag-one indices are preserved.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.BlockCode

variable {γ : Type} {m n t j N₂ L : ℕ}
local notation "Y" => Input γ m n (Vtx m n)
local notation "Prm" => WordParamsX γ m n j N₂ L (21 * 2^141 * t)
local notation "Wd" => WordX j N₂ L (21 * 2^141 * t)

namespace Scheduled

def invert {α β : Type} (x : α) (f : α ↪ β) (b : β) : α :=
  if h : ∃ a, f a = b then h.choose else x

private lemma invert_apply {α β : Type} (x : α) (f : α ↪ β) (a : α) :
    invert x f (f a) = a := by
  have h : ∃ y, f y = f a := ⟨a,rfl⟩
  rw [invert,dite_eq_left h]
  exact f.injective h.choose_spec

def emptySchedule (j a : ℕ) : Schedule j a := by
  have h : ((univ : Finset (Fin (j+a))).powersetCard a).Nonempty :=
    powersetCard_nonempty.mpr (by simp)
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

def starEnum (τ : Fin j → Fin 4) : Fin (tagCount τ 0) ≃ {i // τ i = 0} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype]; exact Fintype.card_fin _)

def raw (ht : 0 < t) : RawSlot t := (.inr ⟨0,by positivity⟩,0,0)

def put (ht : 0 < t) (τ : Fin j → Fin 4) (old : Fin j → RegSlot t)
    (digits : Fin (tagCount τ 0) → Fin 5) (i : Fin j) : RegSlot t :=
  if h : τ i = 0 then
    scheduleSlot t (invert (raw ht) (slotMap t) (old i),digits ((starEnum τ).symm ⟨i,h⟩))
  else old i

def digitsOf (ht : 0 < t) (τ : Fin j → Fin 4)
    (f : {i // τ i = 0 ∨ τ i = 1} → RegSlot t) (u : Fin (tagCount τ 0)) : Fin 5 :=
  (invert (raw ht,0) (scheduleSlot t)
    (f ⟨(starEnum τ u).1, Or.inl (starEnum τ u).2⟩)).2

lemma digitsOf_put (ht : 0 < t) (τ : Fin j → Fin 4) (old : Fin j → RegSlot t)
    (digits : Fin (tagCount τ 0) → Fin 5) :
    digitsOf ht τ (fun i => put ht τ old digits i.1) = digits := by
  funext u
  simp only [digitsOf,put,dite_eq_left (starEnum τ u).2,invert_apply]
  exact congrArg digits ((starEnum τ).symm_apply_apply u)

def undo (ht : 0 < t) (τ : Fin j → Fin 4)
    (f : {i // τ i = 0 ∨ τ i = 1} → RegSlot t) (i : {i // τ i = 0 ∨ τ i = 1}) : RegSlot t :=
  if τ i.1 = 0 then slotMap t (invert (raw ht,0) (scheduleSlot t) (f i)).1
  else f i

lemma undo_put (ht : 0 < t) (τ : Fin j → Fin 4) (old : Fin j → RegSlot t)
    (digits : Fin (tagCount τ 0) → Fin 5)
    (hr : ∀ i, τ i = 0 → old i ∈ Set.range (slotMap t)) :
    undo ht τ (fun i => put ht τ old digits i.1) = fun i => old i.1 := by
  funext i
  by_cases hi : τ i.1 = 0
  · obtain ⟨v,hv⟩ := hr i.1 hi
    simp only [undo,put,ite_eq_left hi,dite_eq_left hi,← hv,invert_apply]
  · simp only [undo,put,ite_eq_right hi,dite_eq_right hi]

abbrev Packet (j t a : ℕ) := (Fin j → ChronoField) × TerminalBlock t × Schedule j a

def read (ht : 0 < t) (hj : 2^20*t ≤ j) (w : Wd) : Packet j t (tagCount w.1 0) :=
  invert ((fun _ => (false,.inl 0)),none,emptySchedule j _)
    (scheduleBits _ ht hj) ((fun i => (w.2.1.1 i).1),digitsOf ht w.1 w.2.2.2)

def readSchedule (ht : 0 < t) (hj : 2^20*t ≤ j) (w : Wd) : Σ a, Schedule j a :=
  ⟨tagCount w.1 0,(read ht hj w).2.2⟩

def restore (ht : 0 < t) (hj : 2^20*t ≤ j) (w : Wd) : Wd :=
  let v := read ht hj w
  ⟨w.1, ((fun i => (chronoBits ht hj (v.1,v.2.1) i,(w.2.1.1 i).2)),w.2.1.2),
    w.2.2.1,undo ht w.1 w.2.2.2⟩

variable (S : TreeSide γ m n (Vtx m n)) (W : WordParamsX γ m n j N₂ L (21 * 2^141 * t))
    (ht : 0 < t) (hj : 2^20*t ≤ j)
    (records : Input γ m n (Vtx m n) → Fin j → ChronoField)
    (extra : Input γ m n (Vtx m n) → TerminalBlock t)
    (sched : ∀ y : Input γ m n (Vtx m n), Schedule j (tagCount (tagAt S y (j := j)) 0))

def upgrade : Prm :=
  { W with
    bits := fun y => atEdge (S.order y.1.1 y.1.2)
      (scheduleBits _ ht hj (records y,extra y,sched y)).1
    cidx := fun y => put ht (tagAt S y) (W.cidx y)
      (scheduleBits _ ht hj (records y,extra y,sched y)).2 }

local notation "up" => upgrade S W ht hj records extra sched
local notation "orig" => withChrono S W ht hj records extra

variable (y : Input γ m n (Vtx m n))
    (hnd : (S.order y.1.1 y.1.2).Nodup)
    (hlen : (S.order y.1.1 y.1.2).length = j)
    (hr : ∀ i : Fin j, tagAt S y i = 0 → W.cidx y i ∈ Set.range (slotMap t))

include hnd hlen in
theorem read_upgrade : read ht hj (mkWordX S up y) = (records y,extra y,sched y) := by
  let p := scheduleBits _ ht hj (records y,extra y,sched y)
  have he : (fun i => ((mkWordX S up y).2.1.1 i).1) = p.1 := by
    funext i
    have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
    simp only [mkWordX,mkWord,upgrade,List.getElem?_eq_getElem hi,atEdge_read _ _ hnd hlen i,p]
  have hd : digitsOf ht (mkWordX S up y).1 (mkWordX S up y).2.2.2 = p.2 :=
    digitsOf_put ht (tagAt S y) (W.cidx y) p.2
  unfold read
  rw [he,hd]
  exact invert_apply _ (scheduleBits _ ht hj) (records y,extra y,sched y)

include hnd hlen hr in
theorem restore_upgrade : restore ht hj (mkWordX S up y) = mkWordX S orig y := by
  let p := scheduleBits _ ht hj (records y,extra y,sched y)
  have hu : undo ht (mkWordX S up y).1 (mkWordX S up y).2.2.2 =
      (mkWordX S orig y).2.2.2 := undo_put ht (tagAt S y) (W.cidx y) p.2 hr
  have hv := read_upgrade S W ht hj records extra sched y hnd hlen
  unfold restore
  dsimp only
  rw [hu,hv]
  refine congrArg (Sigma.mk (tagAt S y (j := j))) (Prod.ext (Prod.ext ?_ rfl) rfl)
  funext i
  have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
  simp only [mkWordX,mkWord,upgrade,withChrono,List.getElem?_eq_getElem hi,
    atEdge_read _ _ hnd hlen i]

include hnd hlen hr in
theorem collision (z : Y) (hnd' : (S.order z.1.1 z.1.2).Nodup)
    (hlen' : (S.order z.1.1 z.1.2).length = j)
    (hr' : ∀ i : Fin j, tagAt S z i = 0 → W.cidx z i ∈ Set.range (slotMap t))
    (he : mkWordX S up y = mkWordX S up z) :
    mkWordX S orig y = mkWordX S orig z ∧
      (⟨_,sched y⟩ : Σ a, Schedule j a) = ⟨_,sched z⟩ := by
  constructor
  · exact (restore_upgrade S W ht hj records extra sched y hnd hlen hr).symm.trans
      ((congrArg (restore ht hj) he).trans
        (restore_upgrade S W ht hj records extra sched z hnd' hlen' hr'))
  · have h := congrArg (readSchedule ht hj) he
    unfold readSchedule at h
    rw [read_upgrade S W ht hj records extra sched y hnd hlen,
        read_upgrade S W ht hj records extra sched z hnd' hlen'] at h
    exact h

end Scheduled

/-- Equality of the recovered dependent packets implies ordinary equality
of the count functions, even without a prior identification of the
number of stars. -/
theorem equal_mark_counts {a b : ℕ} (u : MarkCounts j a) (v : MarkCounts j b)
    (h : (⟨a,scheduleEmb j a u⟩ : Σ c, Schedule j c) = ⟨b,scheduleEmb j b v⟩) :
    u.val = v.val := by
  let f := fun s : Σ c, Schedule j c => (readSchedule s.2).map Subtype.val
  have hf := congrArg f h
  simpa only [f,readSchedule_correct,Option.map_some,Option.some.injEq] using hf

end TheoremP.Mobius.Deferred
