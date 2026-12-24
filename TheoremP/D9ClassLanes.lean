module

public import TheoremP.D9ClassCover
public import TheoremP.D9RoleWordCollision

@[expose] public section

/-!
# From synchronized class blocks to support image equality

The equality of the concrete outputs supplies both the common augmented
board and the common word. Only the first layout needs to cover the
centers of its witness. The other layout may be different. Nonstar
positions keep exactly the chronological replay obligation of
`image_of_lanes`.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.RoleWord
open Finset Classical Matching Deferred BlockCode ChronoLane ClassFrame

set_option maxHeartbeats 2500000
variable {m n b r j t N₂ L : ℕ} {δ ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)

variable (ks k D : ℕ)
    (F : δ × Fin (5 * 2^r + 2) → (Restriction (m+b) m (n+b) n) → List (Term (n+b) n))
    (query : (Restriction (m+b) m (n+b) n) → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : (Restriction (m+b) m (n+b) n) → State (n+b) n → List (Vtx (n+b) n))
    (i : δ × Fin (5 * 2^r + 2))

local notation "wit" => supWit ks k D (F i) query sat
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "restF" => commitTagF ks k D F query sat i
local notation "K" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
    (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF restF

variable (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L (21 * 2^141 * t))
    (ht : 0 < t) (hj : 2^20*t ≤ j)
    (ds : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Feed m b t)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List (ClassFrame Jt θ t))
    (endsGroup : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Fin j → Bool)
    (sched : ∀ y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n), Schedule j (tagCount (tagAt (TreeSide.ofLog (fun ρ _ => F i ρ)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).log)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).used₀)
      (witnessSeedBit ks k D F query sat i) (commitTagF ks k D F query sat i)) y (j := j)) 0))

local notation "recF" => records ks k D F query sat i endsGroup

local notation "outW" => assign ks k D F query sat i W ht hj ds layout endsGroup sched

variable (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hy : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hyj : y.1.2.card = j)


local notation "xs" => (fun v : Y => Chrono.sequence (Sigma.snd (Sigma.fst v))
    (UnionWitness.log (wit (Sigma.fst v))))
local notation "flags" => (fun (v : Y) (e : E (n+b) n) =>
  (decide (e ∈ logP (UnionWitness.log (wit (Sigma.fst v)))),
   decide (e ∈ witnessSeed ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v))),
   decide (e ∈ witnessActive ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v)))))

variable (z : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hz : z.1.2 ∈ supportFamily n b ks k D (F i z.1.1) (query z.1.1) (sat z.1.1))
    (hzj : z.1.2.card = j)


local notation "centersF" => (fun ρ T =>
  centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T)))))
local notation "outP" => enc (EncData.ofRestriction centersF (mkWordX K outW)) K
local notation "Board" => Finset (E (m+b) m)

include hy hyj hz hzj in
theorem image_of_class_lanes [NeZero N₂] {E₁ E₂ U₁ U₂ : Board} {u v : Fin j → ℕ}
    (he : outP y = outP z)
    (hby : BlockReads ht hj (mkWordX K outW y) (outP y).1
      (y.1.2.map y.1.1.edge) E₁ U₁ (ds y) (layout y) (recF y) u)
    (hbz : BlockReads ht hj (mkWordX K outW z) (outP z).1
      (z.1.2.map z.1.1.edge) E₂ U₂ (ds z) (layout z) (recF z) v)
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (layout y))
    (step : NextBlock (y.1.2.map y.1.1.edge) E₁ U₁ (z.1.2.map z.1.1.edge) E₂ U₂
      (ds y) (ds z) (layout y) (layout z))
    (hrest : ∀ u : Fin j, ∀ e f, (xs y)[u.val]? = some e → (xs z)[u.val]? = some f →
      endsGroup y u = endsGroup z u → flags y e = flags z f →
      ((K).tag y.1.1 y.1.2 e).1 = ((K).tag z.1.1 z.1.2 f).1 →
      ((K).tag y.1.1 y.1.2 e).1 ≠ 0 →
      (((K).tag y.1.1 y.1.2 e).1 = 1 → W.cidx y u = W.cidx z u) →
      (((K).tag y.1.1 y.1.2 e).1 = 2 → W.ex y u = W.ex z u) →
      (((K).tag y.1.1 y.1.2 e).1 = 3 → W.res y u = W.res z u) →
      y.1.1.edge e = z.1.1.edge f) :
    y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge := by
  have hw : mkWordX K outW y = mkWordX K outW z := congrArg Prod.snd he
  have hr := congrArg Prod.fst he
  rw [hw,hr] at hby
  have hcover := hby.cover hbz step
  refine image_of_lanes ks k D F query sat i W ht hj ds layout endsGroup sched
    y hy hyj z hz hzj hw ?_ hrest
  intro e hm htag
  apply hcover
  exact star_in_answers y.1.1 (supWit_star_at ks k D (F i) query sat y.1 hy) hc
    (bitF y.1.1 y.1.2) (restF y.1.1 y.1.2)
    (commitTagF_ne_zero ks k D F query sat i y.1.1 y.1.2) e hm htag

#print axioms image_of_class_lanes
end TheoremP.Mobius.Stage.RoleWord
