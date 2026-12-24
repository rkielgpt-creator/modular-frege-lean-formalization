module

public import TheoremP.D9PendingPaid
public import TheoremP.D9ClassCover

@[expose] public section

/-!
# Supplying the pending marks in the two-history induction

Assume equal earlier observations suffice to identify the next frame
parameters and agree on the ordinary views up through its marker.
The chronological orientation reader then supplies a common pending
set. No separate mark or schedule equality condition is necessary.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 1600000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full

lemma seen_centers (T E₀ U : Board) (xs : List Frm) (a : Orig) :
    a ∈ (collect xs).toFinset ↔ ∃ obs ∈ observations T E₀ U xs, a ∈ obs.1 := by
  rw [List.mem_toFinset,collect,List.mem_flatMap]
  constructor
  · rintro ⟨f,hf,ha⟩
    exact ⟨_,List.mem_map_of_mem hf,List.mem_toFinset.mpr ha⟩
  · rintro ⟨o,ho,ha⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho
    exact ⟨f,hf,List.mem_toFinset.mp ha⟩

theorem next_from_views {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {xs ys : List Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    {lookup lookup' : Term (n+b) n → ι} {family family' : List (Term (n+b) n)}
    (ha : Aligned lookup family (events y.1.1 (wit y.1).log) xs)
    (ha' : Aligned lookup' family' (events z.1.1 (wit z.1).log) ys)
    (ho : Ordered xs) (ho' : Ordered ys)
    (T E₁ U₁ T' E₂ U₂ : Board)
    (step : ∀ (pre pre' : List Frm) (f : Frm) (fs tail' : List Frm),
      xs = pre ++ f::fs → ys = pre' ++ tail' →
      (collect pre).length = (collect pre').length →
      observations T E₁ U₁ pre = observations T' E₂ U₂ pre' →
      ∃ (g : Frm) (gs : List Frm), tail' = g::gs ∧
        f.cs.length = g.cs.length ∧ f.z = g.z ∧ f.src = g.src ∧
        (views ks k D c Lb i query sat word bit y).take (pre.length+1) =
        (views ks k D c Lb i query sat word bit z).take (pre'.length+1)) :
    NextBlock T E₁ U₁ T' E₂ U₂ d d' xs ys := by
  intro pre pre' f fs tail' hx hx' hlen hobs
  obtain ⟨g,gs,rfl,hg,hzg,hsg,hv⟩ := step pre pre' f fs tail' hx hx' hlen hobs
  rw [hx] at ha ho
  rw [hx'] at ha' ho'
  obtain ⟨P,hP,hsub,he⟩ := pending_paid ks k D c Lb i query sat word bit y hy hr pre fs f ha ho
  obtain ⟨P',hP',hsub',he'⟩ := pending_paid ks k D c Lb i query sat word bit z hz hr' pre' gs g ha' ho'
  have hseen : (collect pre).toFinset = (collect pre').toFinset := by
    ext x
    rw [seen_centers T E₁ U₁,seen_centers T' E₂ U₂,hobs]
  rw [hv,hseen,hP'] at hP
  cases Option.some.inj hP
  rw [← hm] at he
  rw [← hm'] at he'
  exact ⟨g,gs,_,rfl,hg,hzg,hsg,hsub,he,hsub',he'⟩

end TheoremP.Mobius.Stage.Ordinary
