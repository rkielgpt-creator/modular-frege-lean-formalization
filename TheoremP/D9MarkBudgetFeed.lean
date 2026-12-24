module

public import TheoremP.D9MarkBudgetTiming

@[expose] public section

/-!
# Installing the paid corrections on the class tape

The tape accepts the flattened stream in its original order and flags
in center order independently. The number of oriented centers is the
length charged to the stream, even when several ranks originally
pointed to an endpoint on the opposite side.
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

open ClassFrame BlockCode
variable {t j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t
local notation "oriented" => markCenter ks k D c Lb i query sat

def markFeed (y : Y) (ht : 0 < t) (C : Finset Full) (digits : List (MarkDigit t))
    (flags : ℕ → Fin 4) : Feed m b t where
  marked := C.image (oriented y)
  digit := fun n => digits[n]?.getD (⟨0,by positivity⟩,false)
  bits := flags

local notation "feed" => markFeed ks k D c Lb i query sat

theorem markFeed_digits (y : Y) (hy : eligible y) (ht : 0 < t)
    (C : Finset Full) (hC : C ⊆ pool y) (digits : List (MarkDigit t))
    (hd : C.card = digits.length) (flags : ℕ → Fin 4) :
    let d := feed y ht C digits flags
    (List.ofFn fun a : Fin d.marked.card => d.digit a) = digits := by
  intro d
  have hlen : d.marked.card = digits.length :=
    (marked_card ks k D c Lb i query sat y hy C hC).trans hd
  refine List.ext_getElem (List.length_ofFn.trans hlen) ?_
  intro idx h₁ h₂
  rw [List.getElem_ofFn]
  simp only [d,markFeed,List.getElem?_eq_getElem h₂,Option.getD_some]

theorem markFeed_mem (y : Y) (hy : eligible y) (ht : 0 < t)
    (C : Finset Full) (hC : C ⊆ pool y) (digits : List (MarkDigit t))
    (flags : ℕ → Fin 4) (xs : List Frm)
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect xs) :
    (feed y ht C digits flags).marked ⊆ (collect xs).toFinset := by
  rw [← hc,← centersAux_reverse]
  exact marked_mem ks k D c Lb i query sat y hy C hC

theorem markFeed_read (y : Y) (hy : eligible y) {ht : 0 < t} {hj : 2^20*t ≤ j}
    (C : Finset Full) (hC : C ⊆ pool y) (digits : List (MarkDigit t))
    (hd : C.card = digits.length) (flags : ℕ → Fin 4)
    {w : SplitWord j N₂ L t} {xs : List Frm} {control : Fin j → ChronoField}
    (h : Recover ht hj w (feed y ht C digits flags) xs control) :
    readDigits ht w = digits :=
  h.2.1.trans (markFeed_digits ks k D c Lb i query sat y hy ht C hC digits hd flags)

end TheoremP.Mobius.Stage.Ordinary
