module

public import TheoremP.D9BlockCollision

@[expose] public section

/-!
# Reading all synchronized class answers on the counted domain

Choose the marks and their digits once. The flags and partner fields
are then functions of the actual embedded support and the two membership
sets. The resulting word still carries the schedule, chronological
records and the base nonstar indices.
-/

noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j (2*n) L (21 * 2^141 * t)
local notation "Board" => Finset (E (m+b) m)

set_option maxHeartbeats 3500000

def supportAt (y : Y) : Board := y.1.2.map y.1.1.edge

def withFlags (E₀ U : Y → Board) (ds : Y → Feed m b t) (layout : Y → List Frm)
    (y : Y) : Feed m b t :=
  { ds y with bits := fun i => (flagsTape (E₀ y) (U y) (supportAt y) (layout y))[i]?.getD 0 }

variable [NeZero (2*n)]
variable (ks k D : ℕ)
    (F : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

local notation "wit" => supWit ks k D F query sat


local notation "side" => TreeSide.ofLog (fun ρ _ => F ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit rest


def visibleAt (W : Prm) (y : Y) : Board :=
  (enc (EncData.ofRestriction (fun ρ T => centersAux (wit ⟨ρ,T⟩).log.reverse)
    (mkWordX side W)) side y).1

local notation "shownAt" => visibleAt ks k D F query sat bit rest

variable (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n) L (21 * 2^141 * t))
    (ht : 0 < t) (hj : 2^20*t ≤ j)
    (E₀ U : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Finset (E (m+b) m))
    (ds : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Feed m b t)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List (ClassFrame Jt θ t))
    (records : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Fin j → ChronoField)

def fullWord (u : Counts side j) : Prm :=
  packed side (installPartners W (shownAt W) supportAt layout) ht hj
    (withFlags E₀ U ds layout) layout records u

theorem fullWord_reads (u : Counts side j) (hb : b ≤ n) (y : Y)
    (hy : y.1.2 ∈ supportFamily n b ks k D (F y.1.1) (query y.1.1) (sat y.1.1))
    (hcard : y.1.2.card = j) (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (ho : Ordered (layout y))
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (layout y))
    (hm : (ds y).marked ⊆ (collect (layout y)).toFinset)
    (hf : y.2 ∈ (side).fictSet y.1.1 y.1.2) :
    let out := fullWord ks k D F query sat bit rest W ht hj E₀ U ds layout records u
    BlockReads ht hj (mkWordX side out y) (shownAt out y) (supportAt y) (E₀ y) (U y)
      (withFlags E₀ U ds layout y) (layout y) (records y) (u y).val := by
  intro out
  have hR := packed_reads ks k D F query sat bit rest
    (installPartners W (shownAt W) supportAt layout) ht hj (withFlags E₀ U ds layout)
    layout records u y hy hcard hr ho hc hm
  obtain ⟨_,_,_,hT,_⟩ := supWit_state ks k D F query sat y.1 hy
  refine ⟨hR, map_edge_matching _ hT, fun _ => rfl, ?_⟩
  intro pre f post hl
  have hst := supWit_treeStars ks k D F query sat y.1 hy
  have hnd := (f1_ofLog (fun ρ _ => F ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
    (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit rest y hst).1
  have hlen : ((side).order y.1.1 y.1.2).length = j := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (congrArg Finset.card (orderOf_toFinset _ _ hst)).trans hcard
  have hd : collect (layout y) = (centersAux (wit y.1).log.reverse).map y.1.1.vertex := by
    rw [centersAux_reverse, hc]
  exact framePartners_supWit (ks := ks) (kt := k) (D := D) hb F query sat bit rest
    (packed side W ht hj (withFlags E₀ U ds layout) layout records u)
    layout y hy pre post f hl hf hlen hd

end TheoremP.Mobius.Stage.ClassFrame
