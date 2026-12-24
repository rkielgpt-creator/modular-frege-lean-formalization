module

public import TheoremP.D9MarkRun
public import TheoremP.D9MarkBudgetFeed
public import TheoremP.D9MarkBudgetTiming

@[expose] public section

/-!
# The oriented correction stream on the actual witness

We choose all corrections before installing the class tape. Every
ordinary stage has a batch, including stages consuming zero digits.
The final number of distinct marked centers equals the total digit
count. Consequently the physical tape returns the actual flattened
stream with no padding. Batch lengths are a separate control field.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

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

def RealRun (y : Y) (bs : List (List (MarkDigit t))) (R : Finset Full) :=
  Run (fixedList r Lb i)
    (fun p : ℕ × List (Step (n+b) n) => priorView ks k D c Lb i query sat word bit y p.2)
    (fun p => sourceAt c Lb i y.1.1 p.1)
    (fun p => future ks k D c Lb i query sat y p.2)
    (oriented y) (pool y) (itinerary (wit y.1).log) ∅ bs R

theorem actual_run (ht : 0 < t) (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t)
    (y : Y) (hy : eligible y) :
    ∃ (bs : List (List (MarkDigit t))), ∃ R,
      RealRun ks k D c Lb i query sat word bit y bs R := by
  let : NeZero (819200*t) := ⟨by positivity⟩
  unfold RealRun
  apply build_run _ _ _ _ _ _ _ (fun e _ => markCenter_at ks k D c Lb i query sat y e) _ _
    (empty_subset _)
  intro p hp A ha
  obtain ⟨pre,hs⟩ := itinerary_mem _ p hp
  exact timed_scan ks k D c Lb i query sat word bit hL hQ y hy hs A ha

theorem run_feed (ht : 0 < t) (y : Y) (hy : eligible y) {j : ℕ} (hj : y.1.2.card = j)
    (bs : List (List (MarkDigit t))) (R : Finset Full)
    (h : RealRun ks k D c Lb i query sat word bit y bs R) :
    let d := markFeed ks k D c Lb i query sat y ht R bs.flatten (fun _ => 0)
    bs.length = (itinerary (wit y.1).log).length ∧
    d.marked ⊆ (((cs) y).map y.1.1.vertex).toFinset ∧
    d.marked.card = bs.flatten.length ∧
    d.marked.card ≤ tagCount (tagAt baseSide y (j := j)) 0 ∧
    (List.ofFn fun i : Fin d.marked.card => d.digit i) = bs.flatten := by
  intro d
  obtain ⟨hr,_,hl,hnum⟩ := Run.cost h
  rw [card_empty,zero_add] at hnum
  have hm := marked_card ks k D c Lb i query sat y hy R hr
  have he := hm.trans hnum
  refine ⟨hl,marked_mem ks k D c Lb i query sat y hy R hr,he,?_,
    markFeed_digits ks k D c Lb i query sat y hy ht R hr bs.flatten hnum (fun _ => 0)⟩
  exact hm.le.trans ((card_le_card hr).trans_eq (budget_tagCount ks k D c Lb i query sat bit y hy hj))

end TheoremP.Mobius.Stage.Ordinary
