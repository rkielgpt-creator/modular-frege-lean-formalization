module

public import TheoremP.D9ClassLanes
public import TheoremP.D9NextPrefix

@[expose] public section

/-!
# One encoding, with two semantic obligations on collisions

Use the actual seed flags, chronological routing, physical partner and
class fields, and all ordinary correction batches in the same word.
The caller still has to choose the chronological nonstar indices and
delimiters. For a collision the two outstanding implications concern
the next stage's visible data and the nonstar edge at each position.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source ChronoLane

variable {m n b t : ℕ}
set_option maxHeartbeats 3200000

variable {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

local notation "F" => c.family r Lb
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat

local notation "oriented" => markCenter ks k D c Lb i query sat

variable {j L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}

local notation "base" => (fun _ : Y => ())
local notation "Prm" => WordParamsX Rs (n+b) n j (2*n) L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

local notation "xs" => (fun v : Y => Chrono.sequence (Sigma.snd (Sigma.fst v))
    (UnionWitness.log (wit (Sigma.fst v))))
local notation "flags" => (fun (v : Y) (e : E (n+b) n) =>
  (decide (e ∈ logP (UnionWitness.log (wit (Sigma.fst v)))),
   decide (e ∈ witnessSeed ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v))),
   decide (e ∈ witnessActive ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v)))))

local notation "centersF" => (fun ρ T =>
  centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T)))))

def AtLayout (y : Y) (fs : List Frm) : Prop :=
  eligible y ∧ MaskAt c Lb i y.1.1 ∧ Ordered fs ∧
    Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) fs

theorem paid_image [NeZero (2*n)] (hb : b ≤ n) (ht : 0 < t) (hj : 2^20*t ≤ j)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t)
    (W : Prm) (E₀ U : Y → Finset Full) (layout : Y → List Frm)
    (endsGroup : Y → Fin j → Bool) :
    ∃ (ds : Y → Feed m b t) (u : Counts baseSide j),
      let out := fullWord ks k D (F i) query sat bitF tags
        (place baseSide W (RoleWord.tags ks k D F query sat i endsGroup))
        ht hj E₀ U ds layout (RoleWord.records ks k D F query sat i endsGroup) u
      ∀ y z : Y,
      AtLayout ks k D c Lb i query sat y (layout y) → y.1.2.card = j →
      AtLayout ks k D c Lb i query sat z (layout z) → z.1.2.card = j →
      enc (EncData.ofRestriction centersF (mkWordX baseSide out)) baseSide y =
        enc (EncData.ofRestriction centersF (mkWordX baseSide out)) baseSide z →
      (∀ (pre pre' : List Frm) (f : Frm) (fs tail' : List Frm),
        layout y = pre ++ f::fs → layout z = pre' ++ tail' →
        (collect pre).length = (collect pre').length →
        observations (supportAt y) (E₀ y) (U y) pre =
          observations (supportAt z) (E₀ z) (U z) pre' →
        ∃ (g : Frm) (gs : List Frm), tail' = g::gs ∧
          f.cs.length = g.cs.length ∧ f.z = g.z ∧
          (views ks k D c Lb i query sat base bitF y).take (pre.length+1) =
          (views ks k D c Lb i query sat base bitF z).take (pre'.length+1)) →
      (∀ u : Fin j, ∀ e f, (xs y)[u.val]? = some e → (xs z)[u.val]? = some f →
      endsGroup y u = endsGroup z u → flags y e = flags z f →
      ((baseSide).tag y.1.1 y.1.2 e).1 = ((baseSide).tag z.1.1 z.1.2 f).1 →
      ((baseSide).tag y.1.1 y.1.2 e).1 ≠ 0 →
      (((baseSide).tag y.1.1 y.1.2 e).1 = 1 → W.cidx y u = W.cidx z u) →
      (((baseSide).tag y.1.1 y.1.2 e).1 = 2 → W.ex y u = W.ex z u) →
      (((baseSide).tag y.1.1 y.1.2 e).1 = 3 → W.res y u = W.res z u) →
      y.1.1.edge e = z.1.1.edge f) →
      y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge := by
  let recs := RoleWord.records ks k D F query sat i endsGroup
  let placed := place baseSide W (RoleWord.tags ks k D F query sat i endsGroup)
  obtain ⟨ds,u,hpay⟩ := paid_word ks k D c Lb i query sat bitF hb ht hj hL hQ
    placed E₀ U layout recs
  let feed := withFlags E₀ U ds layout
  let old := installPartners W (visibleAt ks k D (F i) query sat bitF tags placed) supportAt layout
  let sched := fun y : Y => scheduleEmb j _ (u y)
  let out := RoleWord.assign ks k D F query sat i old ht hj feed layout endsGroup sched
  have heq : fullWord ks k D (F i) query sat bitF tags placed ht hj E₀ U ds layout recs u = out := by
    rfl
  dsimp only at hpay
  rw [heq] at hpay
  refine ⟨ds,u,?_⟩
  dsimp only
  rw [heq]
  intro y z hy hyj hz hzj he step rest
  obtain ⟨hy,hd,ho,ha⟩ := hy
  obtain ⟨hz,hd',ho',ha'⟩ := hz
  have hc := (events_labels _ _).symm.trans ha.labels
  have hc' := (events_labels _ _).symm.trans ha'.labels
  obtain ⟨hby,bs,R,_,hm,_,hp⟩ := hpay y hy hyj ho hc
  obtain ⟨hbz,bs',R',_,hm',_,hp'⟩ := hpay z hz hzj ho' hc'
  have hw : mkWordX baseSide out y = mkWordX baseSide out z := congrArg Prod.snd he
  rw [← hw] at hp'
  have nxt := next_from_prefix (d := feed y) (d' := feed z) ks k D c Lb i query sat base bitF
    hy hz hp hp' hm hm' hd hd' ha ha' ho ho' (supportAt y) (E₀ y) (U y)
    (supportAt z) (E₀ z) (U z) step
  exact RoleWord.image_of_class_lanes ks k D F query sat i old ht hj feed layout endsGroup sched
    y hy.1 hyj z hz.1 hzj he hby hbz hc nxt rest

end TheoremP.Mobius.Stage.Ordinary
