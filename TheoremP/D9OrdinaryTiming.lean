module

public import TheoremP.D9OrdinaryReplay

@[expose] public section

/-!
# Every new digit refers to a current or future slot.
The old budget is retained. A new correction is drawn from the
stage's local marks. This keeps past centers out of future blocks.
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


private lemma narrow {p q : Term m n → Prop} (hq : ∀ X, q X → p X) :
    ∀ (xs : List (Term m n)) (a j : ℕ) (X : Term m n),
      firstPassB p xs a = some (j,X) → p X ∧ (q X → firstPassB q xs a = some (j,X)) := by
  intro xs
  induction xs with
  | nil => intro a j X h; simp [firstPassB] at h
  | cons Z xs ih =>
    intro a j X h
    rw [firstPassB] at h
    split at h
    · rename_i hy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hy,fun h' => by rw [firstPassB,ite_eq_left h']⟩
    · rename_i hy
      exact ⟨(ih _ _ _ h).1,fun h' => by
        rw [firstPassB,ite_eq_right (mt (hq _) hy)]
        exact (ih _ _ _ h).2 h'⟩


def future (y : Y) (suf : List (Step (n+b) n)) :=
  (fictSet (centersAux (wit y.1).log.reverse) y.2 (centersAux suf.reverse).length).map y.1.1.edge

theorem correction_future (y : Y) (pre suf : List (Step (n+b) n)) :
    correction ks k D c Lb i query sat y pre suf ⊆ future ks k D c Lb i query sat y suf := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_map.mp he
  exact mem_map.mpr ⟨z,marks_sub _ hz,rfl⟩

theorem future_budget (y : Y) (suf : List (Step (n+b) n)) :
    future ks k D c Lb i query sat y suf ⊆ budget ks k D c Lb i query sat y := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_map.mp he
  obtain ⟨j,h₁,h₂,_,hj⟩ := (mem_filter.mp hz).2
  exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,j,h₁,h₂,Nat.zero_le _,hj⟩,rfl⟩

variable {Q : ℕ}

theorem timed_scan [NeZero Q] (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ Q)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : (wit y.1).log = pre ++ .stage j :: suf)
    (A : Finset (E (m+b) m)) (ha : A ⊆ budget ks k D c Lb i query sat y) :
    ∃ (ds : List (Fin Q)), ∃ C X,
      (priorView ks k D c Lb i query sat word bit y suf).replay
        (fixedList r Lb i) A ds = some (C,X) ∧
      A ⊆ C ∧ C ⊆ budget ks k D c Lb i query sat y ∧ C.card = A.card + ds.length ∧
      C \ A ⊆ future ks k D c Lb i query sat y suf ∧
      sourceAt c Lb i y.1.1 j = some X := by

  let v := priorView ks k D c Lb i query sat word bit y suf
  let B := budget ks k D c Lb i query sat y
  let M := correction ks k D c Lb i query sat y pre suf
  let xs := fixedList r Lb i
  obtain ⟨q,X,hwin,hsrc⟩ := at_support ks k D c Lb i query sat word bit hL y hy hs
  obtain ⟨q',X',hall,hsrc'⟩ := at_support_all ks k D c Lb i query sat word bit hL y hy hs
  have he : X' = X := Option.some.inj (hsrc'.symm.trans hsrc)
  subst X'
  have hm : A ∪ M ⊆ B := union_subset ha (Subset.trans
    (correction_future ks k D c Lb i query sat y pre suf)
    (future_budget ks k D c Lb i query sat y suf))
  have hx := (narrow (p := v.accept B) (q := v.accept B) (fun _ h => h)
    (xs.map Term.clean) 0 q' X hall).1
  have hscan : v.scan (A ∪ M) xs = some (q,X) :=
    (narrow (p := v.accept M) (q := v.accept (A ∪ M))
      (fun _ h => v.accept_mono subset_union_right h)
      (xs.map Term.clean) 0 q X hwin).2 (v.accept_mono hm hx)
  obtain ⟨ds,C,hc,hac,hcb,hcard,hres⟩ := correction_path v xs
    (image_matching ks k D c Lb i query sat word bit y hy) hQ
    (Subset.trans hm (budget_subset ks k D c Lb i query sat word bit y hy)) hscan A subset_union_left
  refine ⟨ds,C,X,?_,hac,Subset.trans hcb hm,hcard,?_,hsrc⟩
  · change v.replay xs A ds = _
    simp [View.replay,hc,hres]
  · intro e h
    exact correction_future ks k D c Lb i query sat y pre suf
      ((mem_union.mp (hcb (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2)

end TheoremP.Mobius.Stage.Ordinary

#print axioms TheoremP.Mobius.Stage.Ordinary.timed_scan
#print axioms TheoremP.Mobius.Stage.Ordinary.same_source_digits
