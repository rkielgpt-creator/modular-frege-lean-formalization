module

public import TheoremP.D9RunFeed
public import TheoremP.D9JointWord

@[expose] public section

/-!
# Reading all corrected sources from the common word and earlier views

The replay function uses the concatenated stream and batch lengths,
including zero lengths. It never takes a restriction, a hidden source
index, the budget, or the original orientation as input. Views must
still be supplied by the outer decoder at the corresponding stages.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

variable {M N Q : ℕ} {α : Type}

def readMarks (xs : List (Term M N)) :
    List (View M N) → List ℕ → List (Fin Q × Bool) → Finset (E M N) →
      Option (Finset (E M N) × List (Option (Term M N)) × Finset (Vtx M N))
  | [], [], [], A => some (A,[],∅)
  | v::vs, n::ns, ds, A => do
    let (C,X,P) ← v.readBatch xs A (ds.take n)
    let (R,Y,W) ← readMarks xs vs ns (ds.drop n) C
    pure (R,some X::Y,P ∪ W)
  | _, _, _, _ => none

theorem Run.read {xs : List (Term M N)} {view : α → View M N}
    {src : α → Option (Term M N)} {live : α → Finset (E M N)}
    {center : E M N → Vtx M N} {B A R : Finset (E M N)}
    {ps : List α} {bs : List (List (Fin Q × Bool))}
    (h : Run xs view src live center B ps A bs R) :
    readMarks xs (ps.map view) (bs.map List.length) bs.flatten A =
      some (R,ps.map src,(R \ A).image center) := by
  induction h with
  | nil => simp [readMarks]
  | @cons p ps A C R ds bs X hr hs hsub _ _ tail ih =>
    have hcr := tail.cost.2.1
    have hdiff : R \ A = (C \ A) ∪ (R \ C) := by
      ext e
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => if hc : e ∈ C then .inl ⟨hc,h.2⟩ else .inr ⟨h.1,hc⟩,
        fun h => h.elim (fun z => ⟨hcr z.1,z.2⟩) (fun z => ⟨z.1,fun he => z.2 (hsub he)⟩)⟩
    simp [readMarks,hr,ih,hs,hdiff,image_union]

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

def views (y : Y) :=
  (itinerary (wit y.1).log).map fun p => priorView ks k D c Lb i query sat word bit y p.2

def sources (y : Y) :=
  (itinerary (wit y.1).log).map fun p => sourceAt c Lb i y.1.1 p.1

theorem read_actual (y : Y) (hy : eligible y) (bs : List (List (MarkDigit t)))
    (R : Finset Full) (h : RealRun ks k D c Lb i query sat word bit y bs R)
    {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {fs : List (ClassFrame Jt θ t)} {r' : Fin j → ChronoField} {u : Fin j → ℕ}
    (flags : ℕ → Fin 4)
    (hw : Reads ht hj w (markFeed ks k D c Lb i query sat y ht R bs.flatten flags) fs r' u) :
    readMarks (fixedList r Lb i) (views ks k D c Lb i query sat word bit y)
      (bs.map List.length) (readDigits ht (Scheduled.restore ht hj w)) ∅ =
      some (R,sources ks k D c Lb i query sat y,R.image (oriented y)) := by
  obtain ⟨hr,_,_,hnum⟩ := Run.cost h
  rw [card_empty,zero_add] at hnum
  rw [markFeed_read ks k D c Lb i query sat y hy R hr bs.flatten hnum flags hw.recovered]
  have hrd := Run.read h
  rw [sdiff_empty] at hrd
  exact hrd

end TheoremP.Mobius.Stage.Ordinary
