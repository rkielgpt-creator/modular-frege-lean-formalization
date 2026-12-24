module

public import TheoremP.D9NextViews
public import TheoremP.D9SourceTraceMask

@[expose] public section

/-!
# Reading the source mask at the current ordinary marker

Equal view prefixes give equal lists of corrected original terms.
The projection to stages retains every marker, even an unpaired last
one. On the tagged network the C field of the corrected source is
precisely the parameter of the class code.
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


variable {j N₂ L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full


def stageNo : ℕ ⊕ Orig → Option ℕ
  | .inl i => some i
  | .inr _ => none

lemma no_markers (l : List Orig) :
    (l.map (Sum.inr (α := ℕ))).filterMap stageNo = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stageNo]

lemma stageNos (ρ : Rs) (l : List (Step (n+b) n)) :
    (itinerary l).map Prod.fst = (events ρ l).filterMap stageNo := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [itinerary,events,List.filterMap_append,ih,stageNo]

lemma marker_at {ev : List (ℕ ⊕ Orig)}
    {lookup : Term (n+b) n → Board} {family : List (Term (n+b) n)}
    (pre fs : List Frm) (f : Frm)
    (h : Aligned lookup family ev (pre ++ f::fs)) :
    ∃ a J, (ev.filterMap stageNo)[pre.length]? = some a ∧ family[a]? = some J ∧
      lookup J = f.src := by
  induction pre generalizing ev with
  | nil =>
    rw [List.nil_append] at h
    cases h with
    | frame hf he _ => exact ⟨_,_,rfl,hf,he⟩
  | cons g pre ih =>
    rw [List.cons_append] at h
    cases h with
    | frame _ _ ht =>
      obtain ⟨a,J,ha,hj,hs⟩ := ih ht
      refine ⟨a,J,?_,hj,hs⟩
      simp only [List.filterMap_cons,stageNo,List.filterMap_append,no_markers,
        List.nil_append,List.length_cons,List.getElem?_cons_succ]
      exact ha

def MaskAt (ρ : Rs) :=
  ∀ a J, (F i ρ)[a]? = some J →
    (sourceAt c Lb i ρ a).map Term.C = some (c.read J)

theorem read_mask (y : Y) (hd : MaskAt c Lb i y.1.1)
    (pre fs : List Frm) (f : Frm)
    (ha : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) (pre ++ f::fs)) :
    (((sources ks k D c Lb i query sat y).take (pre.length+1))[pre.length]?).bind
      (fun u => u.map Term.C) = some f.src := by
  obtain ⟨a,J,hq,hj,hs⟩ := marker_at pre fs f ha
  rw [← stageNos,List.getElem?_map] at hq
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [List.getElem?_take]
  simp only [lt_add_one,ite_true,sources,List.getElem?_map,hp,Option.map_some,Option.bind_some]
  exact (hd _ _ hj).trans (congrArg some hs)

theorem next_from_prefix {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {xs ys : List Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    (hd : MaskAt c Lb i y.1.1) (hd' : MaskAt c Lb i z.1.1)
    (ha : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) xs)
    (ha' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) ys)
    (ho : Ordered xs) (ho' : Ordered ys)
    (T E₁ U₁ T' E₂ U₂ : Board)
    (step : ∀ (pre pre' : List Frm) (f : Frm) (fs tail' : List Frm),
      xs = pre ++ f::fs → ys = pre' ++ tail' →
      (collect pre).length = (collect pre').length →
      observations T E₁ U₁ pre = observations T' E₂ U₂ pre' →
      ∃ (g : Frm) (gs : List Frm), tail' = g::gs ∧
        f.cs.length = g.cs.length ∧ f.z = g.z ∧
        (views ks k D c Lb i query sat word bit y).take (pre.length+1) =
        (views ks k D c Lb i query sat word bit z).take (pre'.length+1)) :
    NextBlock T E₁ U₁ T' E₂ U₂ d d' xs ys := by
  apply next_from_views ks k D c Lb i query sat word bit hy hz hr hr' hm hm' ha ha' ho ho'
  intro pre pre' f fs tail' hx hx' hlen hobs
  obtain ⟨g,gs,rfl,hg,hzg,hv⟩ := step pre pre' f fs tail' hx hx' hlen hobs
  refine ⟨g,gs,rfl,hg,hzg,?_,hv⟩
  rw [hx] at ha
  rw [hx'] at ha'
  obtain ⟨_,_,_,hY⟩ := hr (pre.length+1)
  obtain ⟨_,_,_,hZ⟩ := hr' (pre'.length+1)
  rw [hv,hZ] at hY
  have hl : pre.length = pre'.length := by
    simpa [observations] using congrArg List.length hobs
  have he := congrArg (fun u => u.2.1) (Option.some.inj hY)
  have hy' := read_mask ks k D c Lb i query sat y hd pre fs f ha
  have hz' := read_mask ks k D c Lb i query sat z hd' pre' gs g ha'
  dsimp only at he
  rw [← he,hl,hz'] at hy'
  exact (Option.some.inj hy').symm

end TheoremP.Mobius.Stage.Ordinary

namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light Deferred ModFrege TheoremP.Mobius.NetData

variable {m n b p d a : ℕ} {ι σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)
    (c : MaskCode m n b)
    (hdata : SweepData c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col))
      (fun j => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j)))
    (hn : 0 < n) (r : ℕ)
    (i : ι × Fin (5 * 2^r + 2))

include hdata hn in
theorem sweep_mask_at (ρ : Restriction (m+b) m (n+b) n) :
    Ordinary.MaskAt c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) i ρ := by
  intro k J h
  obtain ⟨X,hx,_,he,_⟩ := sweep_source_index G g τ c hdata hn r i ρ k J (c.read J) h rfl
  rw [Ordinary.sourceAt,hx,Option.map_some,Option.map_some]
  exact congrArg some he

end TheoremP.Mobius.Stage
