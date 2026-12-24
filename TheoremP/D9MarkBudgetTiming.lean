module

public import TheoremP.D9MarkBudgetOrient

@[expose] public section

/-!
# The timing of the oriented corrections

Every increment from the actual stage scan is an edge in the remaining
part of the zip. The image of an increment under the encoder's single
orientation function therefore lies entirely in the designated suffix.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
set_option maxHeartbeats 1600000

variable {m n b : ℕ} {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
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

open ClassFrame
variable {t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t
local notation "oriented" => markCenter ks k D c Lb i query sat

theorem marked_future (y : Y) (hy : eligible y)
    (xs : List Frm) (u : ℕ) (suf : List (Step (n+b) n))
    (hc : ((cs) y).map y.1.1.vertex = collect xs)
    (hs : (centersAux suf.reverse).length = (collect (xs.take u)).length)
    (C : Finset Full) (hC : C ⊆ future ks k D c Lb i query sat y suf) :
    C.image (oriented y) ⊆ (collect (xs.drop u)).toFinset := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he,rfl⟩ := mem_map.mp (hC ha)
  rw [hs] at he
  obtain ⟨v,hv,hl,_,hp,hm⟩ := Source.marked_position y.1.1 ((cs) y) y.2 xs u hc he
  rw [markCenter_zip ks k D c Lb i query sat y hy (List.getElem_mem hv) (List.getElem_mem hl) hp]
  exact hm

/-- The frame at the stage marker is included, even if this frame is
the last and the class query stops partway through. -/
theorem marked_suffix (y : Y) (hy : eligible y)
    (pre fs : List Frm) (f : Frm) (suf : List (Step (n+b) n))
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (pre ++ f::fs))
    (hs : (centersAux suf).length = (collect pre).length)
    (C : Finset Full) (hC : C ⊆ future ks k D c Lb i query sat y suf) :
    C.image (oriented y) ⊆ (collect (f::fs)).toFinset := by
  have hh : (centersAux suf.reverse).length =
      (collect ((pre ++ f::fs).take pre.length)).length := by
    rw [centersAux_reverse,List.length_reverse,hs,List.take_left]
  have ha := marked_future ks k D c Lb i query sat y hy (pre ++ f::fs) pre.length suf
    (by change (centersAux (wit y.1).log.reverse).map _ = _; rwa [centersAux_reverse])
    hh C hC
  rwa [List.drop_left] at ha

end TheoremP.Mobius.Stage.Ordinary
