module

public import TheoremP.D9PaidPrefix
public import TheoremP.D9MarkStages

@[expose] public section

/-!
# Paying for every ordinary-stage correction on the counted domain

All correction digits, orientation bits and batch lengths come from
the same packed word. The outer reconstruction still has to supply
the observable views, including the order of the stages. The reader
takes no list of counts, orientations or hidden indices as input.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

def readPaid {M N t j N₂ L : ℕ} (ht : 0 < t) (hj : 2^20*t ≤ j)
    (xs : List (Term M N)) (vs : List (View M N)) (w : SplitWord j N₂ L t) :
    Option (Finset (E M N) × List (Option (Term M N)) × Finset (Vtx M N)) := do
  let counts ← countsFrom ht hj w
  let digits := readDigits ht (Scheduled.restore ht hj w)
  readMarks xs vs (splitSizes counts digits.length vs.length) digits ∅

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



def Prefixes (ht : 0 < t) (hj : 2^20*t ≤ j) (y : Y)
    (bs : List (List (MarkDigit t))) (R : Finset Full) (w : SplitWord j N₂ L t) : Prop :=
  let ps := itinerary (wit y.1).log
  let valid := Run (Q := 819200*t) (fixedList r Lb i)
    (fun p : ℕ × List (Step (n+b) n) => priorView ks k D c Lb i query sat word bit y p.2)
    (fun p => sourceAt c Lb i y.1.1 p.1)
    (fun p => future ks k D c Lb i query sat y p.2)
    (oriented y) (pool y)
  ∀ q, ∃ C, valid (ps.take q) ∅ (bs.take q) C ∧ valid (ps.drop q) C (bs.drop q) R ∧
    readPrefix ht hj (fixedList r Lb i) ((views ks k D c Lb i query sat word bit y).take q) w =
      some (C,(sources ks k D c Lb i query sat y).take q,C.image (oriented y))

theorem paid_run (ht : 0 < t) (hj : 2^20*t ≤ j)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t)
    (y : Y) (hy : eligible y) (hyj : y.1.2.card = j) :
    ∃ (bs : List (List (MarkDigit t))) (R : Finset Full)
      (u : MarkCounts j (tagCount (tagAt baseSide y (j := j)) 0)),
      RealRun ks k D c Lb i query sat word bit y bs R ∧
      (R.image (oriented y)).card = bs.flatten.length ∧
      (R.image (oriented y)) ⊆ (((cs) y).map y.1.1.vertex).toFinset ∧
      ∀ (flags : ℕ → Fin 4) (fs : List (ClassFrame Jt θ t)) (control : Fin j → ChronoField)
        (w : SplitWord j N₂ L t),
        Reads ht hj w (markFeed ks k D c Lb i query sat y ht R bs.flatten flags)
          fs control u.val →
        readPaid ht hj (fixedList r Lb i) (views ks k D c Lb i query sat word bit y) w =
          some (R,sources ks k D c Lb i query sat y,R.image (oriented y)) ∧
        Prefixes ks k D c Lb i query sat word bit ht hj y bs R w := by
  obtain ⟨bs,R,hr⟩ := actual_run ks k D c Lb i query sat word bit ht hL hQ y hy
  obtain ⟨hlen,hmem,hm,hcost,_⟩ := run_feed ks k D c Lb i query sat word bit ht y hy hyj bs R hr
  have hc := hm.symm.le.trans hcost
  have hsize : bs.length ≤ j+1 := by
    rw [hlen,← hyj]
    exact itinerary_supWit ks k D (F i) query sat y.1 hy.1
  refine ⟨bs,R,pay j bs hc,hr,hm,hmem,?_⟩
  intro flags fs control w hw
  have hread := read_actual ks k D c Lb i query sat word bit y hy bs R hr flags hw
  have hlen' : (views ks k D c Lb i query sat word bit y).length = bs.length := by
    rw [views,List.length_map,hlen]
  obtain ⟨hsub,_,_,he⟩ := Run.cost hr
  rw [card_empty,zero_add] at he
  have hd := markFeed_read ks k D c Lb i query sat y hy R hsub bs.flatten he flags hw.recovered
  refine ⟨?_,Run.read_prefix hr hsize w hw.counts hd⟩
  unfold readPaid
  rw [hw.counts]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hlen',hd,splitSizes_ok bs hc hsize]
  rw [hd] at hread
  exact hread

end TheoremP.Mobius.Stage.Ordinary
