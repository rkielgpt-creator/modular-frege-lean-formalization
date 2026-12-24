module

public import TheoremP.D9OrdinaryWitness
public import TheoremP.D9OrdinaryAll
public import TheoremP.D9OrdinaryMarks
public import TheoremP.D9FreshWit

@[expose] public section

/-!
# Correcting the ordinary-stage scan from a digit block

Every transcript has a single correction budget, independent of stage.
The stage decoder uses its current record of previously learned edges
and a finite list of dense indices. Each digit adds a fresh edge to
the record. The restriction and the budget are absent from the decoder.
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


def budget (y : Y) :=
  (fictSet (centersAux (wit y.1).log.reverse) y.2 0).map y.1.1.edge

theorem image_matching (y : Y) (hy : Counted ks k D c Lb i query sat y) :
    IsMatching (enc dt baseSide y).1 := by
  have Wp : WordParams (Restriction (m+b) m (n+b) n) (n+b) n
      ((baseSide).order y.1.1 y.1.2).length 1 1 :=
    ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
  obtain ⟨-,hlay⟩ := hlayer_supWit (ks := ks) (kt := k) (D := D) (F i) query sat bit tags Wp y
    hy.1 (commitTagF_ne_zero ks k D F query sat i _ _) hy.2 rfl
  exact (mem_filter.mp hlay).2.1

theorem budget_subset (y : Y) (hy : Counted ks k D c Lb i query sat y) :
    budget ks k D c Lb i query sat y ⊆ (enc dt baseSide y).1 := by
  rw [commit_image ks k D F query sat i word bit y hy.1]
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_map.mp he
  exact mem_union_right _ (mem_map.mpr ⟨z,mem_union_right _ hz,rfl⟩)

theorem at_support_all (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : (wit y.1).log = pre ++ .stage j :: suf) :
    ∃ q X, (priorView ks k D c Lb i query sat word bit y suf).scan
        (budget ks k D c Lb i query sat y) (fixedList r Lb i) = some (q,X) ∧
      sourceAt c Lb i y.1.1 j = some X := by
  obtain ⟨hy, hl⟩ := hy
  obtain ⟨-,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = (wit y.1).log at he
  have he' : (wit y.1).used₀ = ends y.1.2 := by rw [supWit,dite_eq_left hy]
  unfold s₀U at hl
  rw [he', ← he] at hl
  unfold priorView budget
  rw [commit_image ks k D F query sat i word bit y hy, ← he]
  exact at_snapshot_all c Lb i hL y.1.1 _ _ k _ _ hx ht hl (he.trans hs)


variable {Q : ℕ}

/-- A successful replay of the mark digits, with the state passed on to
the next ordinary stage. -/
def View.replay {M N : ℕ} (v : View M N) (xs : List (Term M N))
    (A : Finset (E M N)) (ds : List (Fin Q)) : Option (Finset (E M N) × Term M N) := do
  let C ← v.consume xs ds A
  let (_,X) ← v.scan C xs
  pure (C,X)

theorem budget_scan [NeZero Q] (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ Q)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : (wit y.1).log = pre ++ .stage j :: suf)
    (A : Finset (E (m+b) m)) (ha : A ⊆ budget ks k D c Lb i query sat y) :
    ∃ (ds : List (Fin Q)), ∃ C X,
      (priorView ks k D c Lb i query sat word bit y suf).replay
        (fixedList r Lb i) A ds = some (C,X) ∧
      A ⊆ C ∧ C ⊆ budget ks k D c Lb i query sat y ∧ C.card = A.card + ds.length ∧
      sourceAt c Lb i y.1.1 j = some X := by
  obtain ⟨q,X,hwin,hsrc⟩ := at_support_all ks k D c Lb i query sat word bit hL y hy hs
  obtain ⟨ds,C,hc,hac,hcb,hcard,hres⟩ :=
    correction_path (priorView ks k D c Lb i query sat word bit y suf) (fixedList r Lb i)
      (image_matching ks k D c Lb i query sat word bit y hy) hQ
      (budget_subset ks k D c Lb i query sat word bit y hy) hwin A ha
  exact ⟨ds,C,X,by simp [View.replay,hc,hres],hac,hcb,hcard,hsrc⟩

theorem same_source_digits
    {y z : Y} {sy sz : List (Step (n+b) n)} {j l : ℕ}
    (hp : priorView ks k D c Lb i query sat word bit y sy =
          priorView ks k D c Lb i query sat word bit z sz)
    {A C₁ C₂ : Finset (E (m+b) m)} {ds : List (Fin Q)} {X₁ X₂ : Term (m+b) m}
    (hy : (priorView ks k D c Lb i query sat word bit y sy).replay
      (fixedList r Lb i) A ds = some (C₁,X₁))
    (hz : (priorView ks k D c Lb i query sat word bit z sz).replay
      (fixedList r Lb i) A ds = some (C₂,X₂))
    (hs : sourceAt c Lb i y.1.1 j = some X₁)
    (ht : sourceAt c Lb i z.1.1 l = some X₂) :
    C₁ = C₂ ∧ sourceAt c Lb i y.1.1 j = sourceAt c Lb i z.1.1 l := by
  rw [hp,hz] at hy
  obtain ⟨hc,hx⟩ := Prod.mk.inj (Option.some.inj hy)
  exact ⟨hc.symm,by rw [hs,ht,hx]⟩

end TheoremP.Mobius.Stage.Ordinary
