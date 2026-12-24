module

public import TheoremP.D9HinjSplit
public import TheoremP.D9MainS

@[expose] public section

/-!
# Commit-aware rest tags for the masked policy

Affects only the tag argument to the simultaneous window. The underlying
decoder and its word bounds take this argument as a parameter. Tag 1
inserts the new commitments into the encoded matching. Tag 2 identifies
saturation answers and tag 3 identifies the remaining edges. Stars are
handled separately by `tagOf`. The bit is seed membership for the very
same witness used by `supWit`.

Adapted from the optional D9 commit-tags overlay at fc6831486e7b5ee4a0fc8657ecd16027861460bb.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
variable {m n b : ℕ}

theorem commit_tag_two {a d : ℕ} (l : List (Step a d)) (bit : E a d → Bool)
    (e : E a d) (h : (tagRestOf l bit e).1 = 2) : e ∈ satEdges l := by
  have heq : logSats l = satEdges l := by
    clear h
    induction l with
    | nil => rfl
    | cons s l ih => cases s <;> simp [logSats, satEdges, ih]
  rw [← heq]
  unfold tagRestOf at h
  split_ifs at h with h₁ h₂
  · simp at h
  · exact h₂
  · simp at h

variable {γ : Type} {r : ℕ} (ks k D : ℕ)
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : γ × Fin (5 * 2^r + 2)) (ρ : Restriction (m+b) m (n+b) n) (T : Finset (E (n+b) n))

def witnessSeed : Finset (E (n+b) n) :=
  if h : T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) then
    (Classical.choose (exists_cut_of_mem h)).1.1
  else ∅

def witnessActive : Finset (E (n+b) n) :=
  if h : T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) then
    (Classical.choose (exists_cut_of_mem h)).1.2
  else ∅

def witnessSeedBit (e : E (n+b) n) : Bool := decide (e ∈ witnessSeed ks k D F query sat i ρ T)

def commitTagF : E (n+b) n → Fin 4 × Bool :=
  tagRestOf (supWit ks k D (F i) query sat ⟨ρ,T⟩).log
    (witnessSeedBit ks k D F query sat i ρ T)

theorem commitTagF_ne_zero (e : E (n+b) n) :
    (commitTagF ks k D F query sat i ρ T e).1 ≠ 0 :=
  hrest_tagRestOf _ _ _

theorem commitTagF_two (e : E (n+b) n) (he : (commitTagF ks k D F query sat i ρ T e).1 = 2) :
    e ∈ satEdges (supWit ks k D (F i) query sat ⟨ρ,T⟩).log :=
  commit_tag_two _ _ _ he

/-- Use the same seed bit for tag 0 and the three rest positions. -/
theorem commitTagF_bit (e : E (n+b) n) :
    (tagOf (supWit ks k D (F i) query sat ⟨ρ,T⟩).log (witnessSeedBit ks k D F query sat i ρ T)
      (commitTagF ks k D F query sat i ρ T) e).2 =
      decide (e ∈ witnessSeed ks k D F query sat i ρ T) := by
  unfold tagOf commitTagF tagRestOf witnessSeedBit
  split_ifs <;> rfl

theorem commitTagF_witness (h : T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)) :
    let Eset := witnessSeed ks k D F query sat i ρ T
    let U := witnessActive ks k D F query sat i ρ T
    (⟨Eset,U⟩ : Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) ∈ smallIdx n b ks ∧
      ∃ x ∈ treeSt Eset U k (F i ρ) (query ρ) (sat ρ) (k+1) ⟨∅,∅,0,[],[]⟩,
        T ∈ allSupports k x.P x.B ∧
        x.log = (supWit ks k D (F i) query sat ⟨ρ,T⟩).log := by
  simp only [witnessSeed, witnessActive, supWit, dite_eq_left h]
  have hc := Classical.choose_spec (exists_cut_of_mem h)
  exact ⟨hc.1,_,hc.2.1,hc.2.2,rfl⟩

end TheoremP.Mobius.Stage
