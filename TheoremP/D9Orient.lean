module

public import TheoremP.D9OrdinaryTiming
public import TheoremP.D9SplitSlot

@[expose] public section

/-!
# Recovering the oriented marks during the ordinary scan

A rank names an endpoint of a correcting edge in the visible matching.
That endpoint need not be the center used to create the edge. The extra
bit selects the actual center. Computing the new notices from a digit
block does not require knowing the old centers or the input restriction.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode

variable {M N Q : ℕ}

def pickEnd (e : E M N) (b : Bool) : Vtx M N :=
  if b then .inl e.1 else .inr e.2

lemma pickEnd_at (e : E M N) (w : Vtx M N) (h : At w e) : ∃ b, pickEnd e b = w := by
  cases w with
  | inl i => exact ⟨true, congrArg Sum.inl (show e.1 = i from h)⟩
  | inr i => exact ⟨false, congrArg Sum.inr (show e.2 = i from h)⟩

def View.notices (v : View M N) (xs : List (Term M N)) :
    List (Fin Q × Bool) → Finset (E M N) → Option (Finset (Vtx M N))
  | [], _ => some ∅
  | d :: ds, A => do
    let e ← v.correct xs A d.1
    let R ← v.notices xs ds (insert e A)
    pure (if e ∈ A then R else insert (pickEnd e d.2) R)

theorem oriented_digits (v : View M N) (xs : List (Term M N)) (C : Finset (E M N))
    (center : E M N → Vtx M N) (hc : ∀ e ∈ C, At (center e) e)
    (ds : List (Fin Q)) (A : Finset (E M N))
    (he : v.consume xs ds A = some C) :
    A ⊆ C ∧ ∃ out : List (Fin Q × Bool), out.map Prod.fst = ds ∧
      v.notices xs out A = some ((C \ A).image center) := by
  induction ds generalizing A with
  | nil =>
    rw [View.consume] at he
    cases Option.some.inj he
    exact ⟨Subset.rfl,[],rfl,by simp [View.notices]⟩
  | cons d ds ih =>
    rw [View.consume] at he
    cases h : v.correct xs A d with
    | none => simp [h] at he
    | some e =>
      rw [h,Option.bind_some] at he
      obtain ⟨hsub,out,hd,hr⟩ := ih _ he
      obtain ⟨b,hb⟩ := pickEnd_at e _ (hc e (hsub (mem_insert_self _ _)))
      refine ⟨Subset.trans (subset_insert _ _) hsub, (d,b)::out, by simp [hd], ?_⟩
      by_cases hm : e ∈ A
      · rw [insert_eq_of_mem hm] at hr
        simp [View.notices,h,hm,hr]
      · have hdiff : C \ A = insert e (C \ insert e A) := by
          ext f
          by_cases hf : f = e
          · subst f
            simp [hm,hsub (mem_insert_self _ _)]
          · simp [hf]
        rw [hdiff,image_insert]
        simp [View.notices,h,hr,hb,hm]

theorem oriented_replay (v : View M N) (xs : List (Term M N)) {A C : Finset (E M N)}
    {X : Term M N} {ds : List (Fin Q)} (he : v.replay xs A ds = some (C,X))
    (center : E M N → Vtx M N) (hc : ∀ e ∈ C, At (center e) e) :
    ∃ out : List (Fin Q × Bool), out.map Prod.fst = ds ∧
      v.notices xs out A = some ((C \ A).image center) := by
  apply (oriented_digits v xs C center hc ds A _).2
  unfold View.replay at he
  cases h : v.consume xs ds A with
  | none => simp [h] at he
  | some B =>
    cases hr : v.scan B xs with
    | none => simp [h,hr] at he
    | some pair =>
      simp [h,hr] at he
      exact congrArg some he.1

end TheoremP.Mobius.Stage.Ordinary
