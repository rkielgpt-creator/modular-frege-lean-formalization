module

public import TheoremP.D9RoleWord

@[expose] public section

/-!
# Collision consequences of the role word

Comparisons below use the actual edges at the same chronological
position in two witnesses. No shared physical edge order is assumed.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.RoleWord
open Finset Classical Matching Deferred BlockCode ChronoLane ClassFrame

set_option maxHeartbeats 2500000
variable {m n b r j t N₂ L : ℕ} {δ ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j N₂ L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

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

variable (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L (21 * 2^141 * t)) (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Feed m b t)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List (ClassFrame Jt θ t)) (endsGroup : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Fin j → Bool)
    (sched : ∀ y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n), Schedule j (tagCount (tagAt (TreeSide.ofLog (fun ρ _ => F i ρ)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).log)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).used₀)
      (witnessSeedBit ks k D F query sat i) (commitTagF ks k D F query sat i)) y (j := j)) 0))

local notation "recF" => records ks k D F query sat i endsGroup
local notation "κF" => tags ks k D F query sat i endsGroup
local notation "placed" => place K W κF
local notation "baseW" => overlay K placed (install ht placed ds layout)
local notation "auxF" => (fun y => spill (ds y) ht (layout y) 0 0)

local notation "outW" => assign ks k D F query sat i W ht hj ds layout endsGroup sched

variable (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (hy : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hyj : y.1.2.card = j)


local notation "xs" => (fun v : Y => Chrono.sequence (Sigma.snd (Sigma.fst v))
    (UnionWitness.log (wit (Sigma.fst v))))
local notation "flags" => (fun (v : Y) (e : E (n+b) n) =>
  (decide (e ∈ logP (UnionWitness.log (wit (Sigma.fst v)))),
   decide (e ∈ witnessSeed ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v))),
   decide (e ∈ witnessActive ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v)))))

variable (z : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (hz : z.1.2 ∈ supportFamily n b ks k D (F i z.1.1) (query z.1.1) (sat z.1.1))
    (hzj : z.1.2.card = j)

include hy hyj hz hzj in
theorem collision (he : mkWordX K outW y = mkWordX K outW z) :
    recF y = recF z ∧ auxF y = auxF z ∧ (⟨_,sched y⟩ : Σ a, Schedule j a) = ⟨_,sched z⟩ := by
  have h := congrArg (packet ht hj) he
  rw [read_roles ks k D F query sat i W ht hj ds layout endsGroup sched y hy hyj,
      read_roles ks k D F query sat i W ht hj ds layout endsGroup sched z hz hzj] at h
  exact ⟨(Prod.mk.inj h).1,Prod.mk.inj (Prod.mk.inj h).2⟩

include hy hyj hz hzj in
theorem collision_at (he : mkWordX K outW y = mkWordX K outW z) (u : Fin j) :
    ∃ e f, (xs y)[u.val]? = some e ∧ (xs z)[u.val]? = some f ∧
      endsGroup y u = endsGroup z u ∧ flags y e = flags z f ∧
      ((K).tag y.1.1 y.1.2 e).1 = ((K).tag z.1.1 z.1.2 f).1 ∧
      (((K).tag y.1.1 y.1.2 e).1 = 1 → W.cidx y u = W.cidx z u) ∧
      (((K).tag y.1.1 y.1.2 e).1 = 2 → W.ex y u = W.ex z u) ∧
      (((K).tag y.1.1 y.1.2 e).1 = 3 → W.res y u = W.res z u) := by
  have hc := (collision ks k D F query sat i W ht hj ds layout endsGroup sched y hy hyj z hz hzj he).1
  have hk : κF y = κF z := by unfold tags;rw [hc]
  obtain ⟨e,hye,hyb,hyt,hyf⟩ := (Chrono.controls_supWit ks k D F query sat i _ _ hy hyj
    (bitF y.1.1 y.1.2) (endsGroup y)).2.2.2 u
  obtain ⟨f,hze,hzb,hzt,hzf⟩ := (Chrono.controls_supWit ks k D F query sat i _ _ hz hzj
    (bitF z.1.1 z.1.2) (endsGroup z)).2.2.2 u
  have hyi := read_index ks k D F query sat i W ht hj ds layout endsGroup sched y hy hyj u
  have hzi := read_index ks k D F query sat i W ht hj ds layout endsGroup sched z hz hzj u
  dsimp only at hyi hzi
  rw [he,hk] at hyi
  have hu : κF z u = ((K).tag y.1.1 y.1.2 e).1 := (congrFun hk u).symm.trans hyt
  refine ⟨e,f,hye,hze,hyb.symm.trans ((congrArg Prod.fst (congrFun hc u)).trans hzb),
    hyf.symm.trans ((congrArg (fun d => Chrono.answerFlags d.2) (congrFun hc u)).trans hzf),
    hu.symm.trans hzt,?_,?_,?_⟩
  · intro h
    exact Option.some.inj ((hyi.1 (hu.trans h)).symm.trans (hzi.1 (hu.trans h)))
  · intro h
    exact Option.some.inj ((hyi.2.1 (hu.trans h)).symm.trans (hzi.2.1 (hu.trans h)))
  · intro h
    exact Option.some.inj ((hyi.2.2 (hu.trans h)).symm.trans (hzi.2.2 (hu.trans h)))


include hy hyj hz hzj in
/-- One-sided coverage suffices because both restrictions act injectively.
Stars may be accounted for in bulk, while the other positions are replayed
one at a time. -/
theorem image_of_lanes (he : mkWordX K outW y = mkWordX K outW z)
    (hstar : ∀ e ∈ y.1.2, ((K).tag y.1.1 y.1.2 e).1 = 0 →
      y.1.1.edge e ∈ z.1.2.map z.1.1.edge)
    (hrest : ∀ u : Fin j, ∀ e f, (xs y)[u.val]? = some e → (xs z)[u.val]? = some f →
      endsGroup y u = endsGroup z u → flags y e = flags z f →
      ((K).tag y.1.1 y.1.2 e).1 = ((K).tag z.1.1 z.1.2 f).1 →
      ((K).tag y.1.1 y.1.2 e).1 ≠ 0 →
      (((K).tag y.1.1 y.1.2 e).1 = 1 → W.cidx y u = W.cidx z u) →
      (((K).tag y.1.1 y.1.2 e).1 = 2 → W.ex y u = W.ex z u) →
      (((K).tag y.1.1 y.1.2 e).1 = 3 → W.res y u = W.res z u) →
      y.1.1.edge e = z.1.1.edge f) :
    y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge := by
  obtain ⟨_,hset,hlen,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy hyj
    (bitF y.1.1 y.1.2) (endsGroup y)
  have hzset : (xs z).toFinset = z.1.2 :=
    (Chrono.controls_supWit ks k D F query sat i _ _ hz hzj
      (bitF z.1.1 z.1.2) (endsGroup z)).2.1
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_map,card_map,hyj,hzj])
  intro g hg
  obtain ⟨e,hey,rfl⟩ := mem_map.mp hg
  by_cases h : ((K).tag y.1.1 y.1.2 e).1 = 0
  · exact hstar e hey h
  have hm : e ∈ xs y := List.mem_toFinset.mp (by rw [hset];exact hey)
  obtain ⟨a,ha,hae⟩ := List.getElem_of_mem hm
  let u : Fin j := ⟨a,ha.trans_eq hlen⟩
  have hu : (xs y)[u.val]? = some e := by
    change (xs y)[a]? = some e
    rw [List.getElem?_eq_getElem ha,hae]
  obtain ⟨p,f,hp,hf,hb,hr,htg,hc,hx,hs⟩ :=
    collision_at ks k D F query sat i W ht hj ds layout endsGroup sched y hy hyj z hz hzj he u
  have hpe := Option.some.inj (hp.symm.trans hu)
  subst p
  apply mem_map.mpr
  refine ⟨f,?_,(hrest u e f hu hf hb hr htg h hc hx hs).symm⟩
  rw [← hzset,List.mem_toFinset]
  exact List.mem_of_getElem? hf

#print axioms image_of_lanes
#print axioms collision_at
end TheoremP.Mobius.Stage.RoleWord



