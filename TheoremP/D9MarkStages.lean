module

public import TheoremP.D9MarkRun
public import TheoremP.D9SlotPull

@[expose] public section

/-!
# Number of chronological correction batches

A marker contributes one entry even if the corresponding batch is empty.
The selected tree has fuel `kt + 1`, and every counted support has at
least `kt` edges. Hence at most one batch lies beyond the support length.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred

variable {M N n b : ℕ}

theorem itinerary_length (l : List (Step M N)) :
    (itinerary l).length = l.countP isStageStep := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [itinerary, List.countP_cons, isStageStep, ih]

theorem itinerary_supWit {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (ht : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    (itinerary (supWit ks kt D fam query sat x).log).length ≤ x.2.card + 1 := by
  rw [itinerary_length]
  exact (stages_supWit ks kt D fam query sat x).trans
    (Nat.add_le_add_right (mem_supportFamily ht).2.1 1)

end TheoremP.Mobius.Stage.Ordinary
