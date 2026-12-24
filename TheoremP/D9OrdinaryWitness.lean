module

public import TheoremP.D9OrdinaryStage

@[expose] public section

/-!
# Two support witnesses seen through the same ordinary-stage scan

The priorView records earlier answers, their seed flags, earlier commitments,
and the set of previously used class centers. The scan takes these and
the matching component of the actual encoded output. Its remaining input
is the stage's dense correction. The conditional comparison here isolates
that last input from every other stage-identification condition.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
set_option maxHeartbeats 1600000

variable {m n b : ℕ} {γ W : Type} {r : ℕ}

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
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) word
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

def Counted (y : Y) :=
  y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1) ∧
    y.2 ∈ transcripts CState.opts CState.next
      (s₀U (F i) wit y.1).slots.length (s₀U (F i) wit y.1)

def priorView (y : Y) (old : List (Step (n+b) n)) :=
  observed y.1.1 (enc dt baseSide y).1
    (witnessSeed ks k D F query sat i y.1.1 y.1.2)
    (witnessActive ks k D F query sat i y.1.1 y.1.2) old

def correction (y : Y) (pre suf : List (Step (n+b) n)) :=
  (localMarks (witnessSeed ks k D F query sat i y.1.1 y.1.2)
    (witnessActive ks k D F query sat i y.1.1 y.1.2)
    (F i y.1.1) (wit y.1).log y.2 pre suf).map y.1.1.edge

theorem at_support (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : (wit y.1).log = pre ++ .stage j :: suf) :
    ∃ q X, (priorView ks k D c Lb i query sat word bit y suf).scan
        (correction ks k D c Lb i query sat y pre suf) (fixedList r Lb i) = some (q,X) ∧
      sourceAt c Lb i y.1.1 j = some X := by
  obtain ⟨hy, hl⟩ := hy
  obtain ⟨-,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = (wit y.1).log at he
  have he' : (wit y.1).used₀ = ends y.1.2 := by rw [supWit,dite_eq_left hy]
  unfold s₀U at hl
  rw [he', ← he] at hl
  unfold priorView correction
  rw [commit_image ks k D F query sat i word bit y hy, ← he]
  exact at_snapshot c Lb i hL y.1.1 _ _ k _ _ hx ht hl (he.trans hs)

/-- Different filtered indices are allowed. The equality is at the level of
the fixed visible original, including its graph and allowed dense edges. -/
theorem same_source (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    {y z : Y} (hy : Counted ks k D c Lb i query sat y)
    (hz : Counted ks k D c Lb i query sat z)
    {py sy pz sz : List (Step (n+b) n)} {j l : ℕ}
    (hs : (wit y.1).log = py ++ .stage j :: sy)
    (ht : (wit z.1).log = pz ++ .stage l :: sz)
    (hp : priorView ks k D c Lb i query sat word bit y sy =
          priorView ks k D c Lb i query sat word bit z sz)
    (hm : correction ks k D c Lb i query sat y py sy =
          correction ks k D c Lb i query sat z pz sz) :
    ∃ X, sourceAt c Lb i y.1.1 j = some X ∧ sourceAt c Lb i z.1.1 l = some X := by
  obtain ⟨_,Y₁,hy₁,hy₂⟩ := at_support ks k D c Lb i query sat word bit hL y hy hs
  obtain ⟨_,Y₂,hz₁,hz₂⟩ := at_support ks k D c Lb i query sat word bit hL z hz ht
  rw [hp,hm,hz₁] at hy₁
  exact ⟨Y₁,hy₂,hz₂.trans (congrArg some (Prod.mk.inj (Option.some.inj hy₁)).2)⟩

end TheoremP.Mobius.Stage.Ordinary
