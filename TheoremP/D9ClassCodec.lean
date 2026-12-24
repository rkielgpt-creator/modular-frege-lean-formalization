module

public import TheoremP.D9ClassRead
public import TheoremP.D9ChronoMeta
public import TheoremP.D9OrderLen

@[expose] public section

/-!
# Joint metadata and class-slot recovery on a selected witness

Install both channels in the actual fields of the word. A single read
recovers the complete chronological control stream and mark stream.
The proof works for arbitrary nonzero rest tags, including the separate
commitment tag. The block reader needs a synchronized stage and offset.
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

def joint (S : TreeSide Rs (n+b) n (Vtx (n+b) n)) (W : Prm)
    (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Y → Feed m b t) (layout : Y → List Frm)
    (records : Y → Fin j → ChronoField) : Prm :=
  withChrono S (install ht W ds layout) ht hj records
    (fun y => spill (ds y) ht (layout y) 0 0)

def Recover (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t)
    (d : Feed m b t) (fs : List Frm) (r : Fin j → ChronoField) : Prop :=
  (readChrono ht hj w).1 = r ∧
  (readDigits ht w = List.ofFn fun i : Fin d.marked.card => d.digit i) ∧
  ∀ (pre : List Frm) (f : Frm) (post : List Frm), fs = pre ++ f::post →
    ∀ pending : Finset Orig, pending ⊆ (collect (f::post)).toFinset →
      pending ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset →
      decodeFrame ht w (readChrono ht hj w).2 (collect pre).length
        f.cs.length f.z f.src Jt θ pending =
        some (f.cs.toFinset,fun i => d.bits ((collect pre).length+i.val))


/-- The chronological controls and all mark digits are forced by the
word, even if the two encoders used different layouts. -/
theorem Recover.controls {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {d d' : Feed m b t} {fs gs : List Frm} {r r' : Fin j → ChronoField}
    (h : Recover ht hj w d fs r) (h' : Recover ht hj w d' gs r') :
    r = r' ∧ (List.ofFn fun i : Fin d.marked.card => d.digit i) =
      (List.ofFn fun i : Fin d'.marked.card => d'.digit i) :=
  ⟨h.1.symm.trans h'.1, h.2.1.symm.trans h'.2.1⟩

/-- Collision step for simultaneous blocks. The two hidden boards, their
class selections, center orders, and later blocks may differ. -/
theorem Recover.agree_frame {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {d d' : Feed m b t} {pre pre' fs gs : List Frm} {f g : Frm} {r r' : Fin j → ChronoField}
    (h : Recover ht hj w d (pre ++ f::fs) r) (h' : Recover ht hj w d' (pre' ++ g::gs) r')
    (ho : (collect pre).length = (collect pre').length)
    (ha : f.cs.length = g.cs.length) (hz : f.z = g.z) (hs : f.src = g.src)
    (pending : Finset Orig)
    (hp : pending ⊆ (collect (f::fs)).toFinset)
    (he : pending ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset)
    (hp' : pending ⊆ (collect (g::gs)).toFinset)
    (he' : pending ∩ g.cs.toFinset = d'.marked ∩ g.cs.toFinset) :
    f.cs.toFinset = g.cs.toFinset ∧
      (List.ofFn fun i : Fin f.cs.length => d.bits ((collect pre).length+i.val)) =
      (List.ofFn fun i : Fin g.cs.length => d'.bits ((collect pre').length+i.val)) := by
  let summary := fun o a z s =>
    (decodeFrame ht w (readChrono ht hj w).2 o a z s Jt θ pending).map
      fun p => (p.1,List.ofFn p.2)
  have h1 : summary (collect pre).length f.cs.length f.z f.src =
      some (f.cs.toFinset,List.ofFn fun i : Fin f.cs.length => d.bits ((collect pre).length+i.val)) := by
    unfold summary
    rw [h.2.2 _ _ _ rfl pending hp he,Option.map_some]
  have h2 : summary (collect pre').length g.cs.length g.z g.src =
      some (g.cs.toFinset,List.ofFn fun i : Fin g.cs.length => d'.bits ((collect pre').length+i.val)) := by
    unfold summary
    rw [h'.2.2 _ _ _ rfl pending hp' he',Option.map_some]
  have heq := congrArg (fun o => summary o f.cs.length f.z f.src) ho
  rw [h1] at heq
  have hmid : summary (collect pre').length f.cs.length f.z f.src =
      summary (collect pre').length g.cs.length g.z g.src := by rw [ha,hz,hs]
  exact Prod.mk.inj (Option.some.inj (heq.trans (hmid.trans h2)))

section Witness
variable (ks k D : ℕ)
    (F : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

local notation "wit" => supWit ks k D F query sat

set_option maxHeartbeats 1700000 in
theorem joint_recover (W : Prm) (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (records : Y → Fin j → ChronoField) (y : Y)
    (hy : y.1.2 ∈ supportFamily n b ks k D (F y.1.1) (query y.1.1) (sat y.1.1))
    (hcard : y.1.2.card = j) (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (ho : Ordered (layout y))
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (layout y))
    (hm : (ds y).marked ⊆ (collect (layout y)).toFinset) :
    let S := TreeSide.ofLog (fun ρ _ => F ρ)
      (fun ρ T => (wit ⟨ρ,T⟩).log) (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit rest
    Recover ht hj (mkWordX S (joint S W ht hj ds layout records) y) (ds y) (layout y) (records y) := by
  intro S
  have hst := supWit_treeStars ks k D F query sat y.1 hy
  have hnd : (S.order y.1.1 y.1.2).Nodup :=
    (f1_ofLog (fun ρ _ => F ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
      (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit rest y hst).1
  have hlen : (S.order y.1.1 y.1.2).length = j := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (congrArg Finset.card (orderOf_toFinset _ _ hst)).trans hcard
  have hl : (collect (layout y)).length = (centersAux (wit y.1).log.reverse).length := by
    rw [← hc,centersAux_reverse,List.length_map]
  let aux := fun v => spill (ds v) ht (layout v) 0 0
  have hw := physical_read (fun ρ _ => F ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
      (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit rest ht (withChrono S W ht hj records aux)
      ds layout y hlen hr hl
  have hr' := readChrono_correct S (install ht W ds layout) ht hj records aux y hnd hlen
  refine ⟨congrArg Prod.fst hr',readDigits_correct _ _ _ _ ho hw hm,?_⟩
  intro pre f post hsplit pending hp he
  rw [hsplit] at ho
  refine decodeFrame_correct _ _ _ _ _ _ ho ?_ _ ?_ pending hp he
  · exact hw.trans (by rw [hsplit])
  · exact (congrArg Prod.snd hr').trans (by dsimp [aux]; rw [hsplit])

end Witness
end TheoremP.Mobius.Stage.ClassFrame
