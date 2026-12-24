module

public import TheoremP.TailRank

@[expose] public section
/-! One relabelling suffices for all the partial matchings whose
coefficients must be removed, even for a non-invariant starting space. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical

theorem equal_average {T I : Type} [Fintype T] [Fintype I] (cost : I → ℕ)
    (a : T → Equiv.Perm I) (i : I)
    (trans : ∀ k : I, ∃ e : Equiv.Perm T, ∀ t, a (e t) i = a t k) :
    Fintype.card I * (∑ t, cost (a t i)) = Fintype.card T * ∑ j, cost j := by
  have h (k : I) : (∑ t, cost (a t i)) = ∑ t, cost (a t k) := by
    obtain ⟨e,he⟩ := trans k
    rw [← Equiv.sum_comp e (fun t => cost (a t i))]
    exact sum_congr rfl (fun t _ => congrArg cost (he t))
  calc
    _ = ∑ k : I, ∑ t, cost (a t k) := by
      simp_rw [← h]
      simp
    _ = ∑ _t : T, ∑ j, cost j := by
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => Equiv.sum_comp (a t) cost)
    _ = _ := by simp

variable {p : ℕ} [Fact p.Prime] {V J T : Type}
 [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
 [Fintype T] [Nonempty T]

/-- Expected codimension, with all denominators cleared by a common multiplier.
The final intersection is taken only for a single common choice of t. -/
theorem one_choice (W : Submodule (ZMod p) V) (s : Finset J)
    (C : T → J → Submodule (ZMod p) V) {m : ℕ}
    (b : J → ℕ) (h : ∀ j ∈ s,
      m * (∑ t, gap W (C t j)) ≤ Fintype.card T * b j) :
    ∃ t, m * gap W (⨅ j ∈ s, C t j) ≤ ∑ j ∈ s, b j := by
  by_contra! bad
  have lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=T)) (fun t _ => bad t)
  apply not_le.mpr lt
  calc
    _ ≤ ∑ t, m * (∑ j ∈ s, gap W (C t j)) :=
      sum_le_sum (fun t _ => Nat.mul_le_mul_left _ (gap_sum_le W s (C t)))
    _ = ∑ j ∈ s, m * ∑ t, gap W (C t j) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ j ∈ s, Fintype.card T * b j := sum_le_sum h
    _ = _ := by rw [← mul_sum]; simp
end TheoremP.Graded.Tail
