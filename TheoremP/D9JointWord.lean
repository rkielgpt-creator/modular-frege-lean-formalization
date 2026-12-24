module

public import TheoremP.D9ClassOverlay
public import TheoremP.D9ScheduleLift

@[expose] public section

/-!
# One assignment of the schedule, control, class and commitment fields

The same word that carries the base indices at commitments can be read
without knowing the starting restriction. It yields the mark counts, the
ordered mark digits and the chronological controls. After synchronization
of a block it also yields its center set and flags. We require actual
feeds with the stated bounds.
-/

noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j N₂ L (21 * 2^141 * t)

set_option maxHeartbeats 3500000

abbrev Counts (S : TreeSide Rs (n+b) n (Vtx (n+b) n)) (j : ℕ) :=
  ∀ y : Y, MarkCounts j (tagCount (tagAt S y (j := j)) 0)

def packed (S : TreeSide Rs (n+b) n (Vtx (n+b) n)) (W : Prm)
    (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Y → Feed m b t) (layout : Y → List Frm)
    (records : Y → Fin j → ChronoField) (u : Counts S j) : Prm :=
  Scheduled.upgrade S (overlay S W (install ht W ds layout)) ht hj records
    (fun y => spill (ds y) ht (layout y) 0 0) (fun y => scheduleEmb j _ (u y))

theorem packed_nonstar (S : TreeSide Rs (n+b) n (Vtx (n+b) n)) (W : Prm)
    (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Y → Feed m b t) (layout : Y → List Frm)
    (records : Y → Fin j → ChronoField) (u : Counts S j) (y : Y)
    (i : Fin j) (h : tagAt S y i ≠ 0) :
    (packed S W ht hj ds layout records u).cidx y i = W.cidx y i := by
  simp only [packed, Scheduled.upgrade, Scheduled.put, dite_eq_right h, overlay_nonstar S W _ y i h]

def countsFrom (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t) :
    Option (Fin j → ℕ) :=
  (readSchedule (Scheduled.read ht hj w).2.2).map Subtype.val

structure Reads (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t)
    (d : Feed m b t) (fs : List Frm) (r : Fin j → ChronoField) (u : Fin j → ℕ) : Prop where
  counts : countsFrom ht hj w = some u
  recovered : Recover ht hj (Scheduled.restore ht hj w) d fs r

theorem Reads.initial {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {d d' : Feed m b t} {fs gs : List Frm} {r r' : Fin j → ChronoField} {u v : Fin j → ℕ}
    (hy : Reads ht hj w d fs r u) (hz : Reads ht hj w d' gs r' v) :
    u = v ∧ r = r' ∧ (List.ofFn fun i : Fin d.marked.card => d.digit i) =
      (List.ofFn fun i : Fin d'.marked.card => d'.digit i) :=
  ⟨Option.some.inj (hy.counts.symm.trans hz.counts), hy.recovered.controls hz.recovered⟩

variable (ks k D : ℕ)
    (F : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

local notation "wit" => supWit ks k D F query sat


local notation "side" => TreeSide.ofLog (fun ρ _ => F ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit rest

theorem packed_reads (W : Prm) (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (records : Y → Fin j → ChronoField) (u : Counts side j) (y : Y)
    (hy : y.1.2 ∈ supportFamily n b ks k D (F y.1.1) (query y.1.1) (sat y.1.1))
    (hcard : y.1.2.card = j) (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (ho : Ordered (layout y))
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (layout y))
    (hm : (ds y).marked ⊆ (collect (layout y)).toFinset) :
    Reads ht hj (mkWordX side (packed side W ht hj ds layout records u) y)
      (ds y) (layout y) (records y) (u y).val := by
  let S := side
  have hst := supWit_treeStars ks k D F query sat y.1 hy
  have hnd : (S.order y.1.1 y.1.2).Nodup :=
    (f1_ofLog (fun ρ _ => F ρ) (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
      (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit rest y hst).1
  have hlen : (S.order y.1.1 y.1.2).length = j := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (congrArg Finset.card (orderOf_toFinset _ _ hst)).trans hcard
  have hl : (collect (layout y)).length = (centersAux (wit y.1).log.reverse).length := by
    rw [← hc,centersAux_reverse,List.length_map]
  let aux := fun v => spill (ds v) ht (layout v) 0 0
  let W' := overlay S W (install ht W ds layout)
  let sched := fun v : Y => scheduleEmb j _ (u v)
  have hrg := overlay_install_range (fun ρ _ => F ρ) (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
    (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit rest ht W ds layout y hlen hr hl
  change Reads ht hj (mkWordX S (Scheduled.upgrade S W' ht hj records aux sched) y) _ _ _ _
  constructor
  · unfold countsFrom
    rewrite [Scheduled.read_upgrade S W' ht hj records aux sched y hnd hlen]
    exact congrArg (Option.map Subtype.val) (readSchedule_correct (u y))
  · rw [Scheduled.restore_upgrade S W' ht hj records aux sched y hnd hlen hrg]
    have hh := joint_recover ks k D F query sat bit rest W ht hj ds layout records
      y hy hcard hr ho hc hm
    exact recover_overlay S W (joint S W ht hj ds layout records) y ht hh

end TheoremP.Mobius.Stage.ClassFrame
