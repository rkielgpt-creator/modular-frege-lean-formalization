module

public import TheoremP.Cited
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# The triangular criterion (the linear-algebra half of paper Theorem 4.1(b))

If functionals `D_k` vanish on `A_{j−1} + R_t`, vectors `P_i` lie in `A_j`, and the
pairing matrix `D_k(P_i)` is triangular with nonzero diagonal for some linear order on the
index set, then the classes of the `P_i` are independent in `I_{j,t}/I_{j−1,t}`, so the
layer has dimension at least the number of indices.

In the paper this is the last step of Theorem 4.1(b): the functionals are the `D_{A,C}`
(Lemmas 4.5–4.6, `Functional.lean`), the vectors are the products `P_{A',C'}`, and the
triangularity is Lemma 4.7 plus Izgarshev's ordering (§4.4).

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset Module

namespace TheoremP
open Matching

variable {K : Type*} [Field K] {m n : ℕ}

/-- The subspace `A_{j−1} + R_t` (with `A_{−1} = 0`). -/
def below (K : Type*) [Field K] (m n j t : ℕ) : Submodule K (Alg K m n) :=
  if j = 0 then R K t else A K (j - 1) ⊔ R K t

/-- Independence modulo `W` from a triangular pairing. -/
theorem indep_mod_of_triangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (W : Submodule K (Alg K m n)) (D : ι → Alg K m n →ₗ[K] K) (P : ι → Alg K m n)
    (hW : ∀ k, W ≤ LinearMap.ker (D k)) (hdiag : ∀ i, D i (P i) ≠ 0)
    (htri : ∀ k i, D k (P i) ≠ 0 → k ≤ i) (c : ι → K) (hc : ∑ i, c i • P i ∈ W) :
    c = 0 := by
  by_contra hne
  have hsupp : (univ.filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simpa using hi⟩
  set k := (univ.filter fun i => c i ≠ 0).max' hsupp
  have hk : c k ≠ 0 := by simpa using (univ.filter fun i => c i ≠ 0).max'_mem hsupp
  have hzero : D k (∑ i, c i • P i) = 0 := hW k hc
  rw [map_sum, Finset.sum_eq_single k] at hzero
  · rw [map_smul, smul_eq_mul] at hzero
    exact mul_ne_zero hk (hdiag k) hzero
  · intro i _ hik
    rw [map_smul, smul_eq_mul]
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have hle : i ≤ k := (univ.filter fun i => c i ≠ 0).le_max' i (by simpa using hci)
      by_contra hD
      exact hik (le_antisymm hle (htri k i (right_ne_zero_of_mul hD)))
  · intro h; exact absurd (mem_univ k) h

/-- **The triangular criterion.** -/
theorem card_le_layerDim (p : ℕ) [Fact p.Prime] {j t : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (D : ι → Alg (ZMod p) m n →ₗ[ZMod p] ZMod p) (P : ι → Alg (ZMod p) m n)
    (hP : ∀ i, P i ∈ A (ZMod p) j) (hW : ∀ k, below (ZMod p) m n j t ≤ LinearMap.ker (D k))
    (hdiag : ∀ i, D i (P i) ≠ 0) (htri : ∀ k i, D k (P i) ≠ 0 → k ≤ i) :
    Fintype.card ι ≤ layerDim p m n j t := by
  set W : Submodule (ZMod p) (Alg (ZMod p) m n) := below (ZMod p) m n j t
  set X := A (ZMod p) (m := m) (n := n) j ⊔ R (ZMod p) t
  set S := Submodule.span (ZMod p) (Set.range P)
  have hli : LinearIndependent (ZMod p) P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := indep_mod_of_triangular W D P hW hdiag htri c (by rw [hc]; exact W.zero_mem)
    exact fun i => congrFun this i
  have hS : finrank (ZMod p) S = Fintype.card ι := finrank_span_eq_card hli
  have hinf : S ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvS, hvW⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hvS
    have := indep_mod_of_triangular W D P hW hdiag htri c hvW
    simp [this]
  have hWX : W ≤ X := by
    simp only [W, X, below]
    split_ifs
    · exact le_sup_right
    · exact sup_le_sup_right (Submodule.span_mono (by
        rintro _ ⟨M, hm, hc, rfl⟩; exact ⟨M, hm, by omega, rfl⟩)) _
  have hSX : S ≤ X := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact Submodule.mem_sup_left (hP i))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S W
  rw [hinf, finrank_bot, add_zero] at hsum
  have hle : finrank (ZMod p) ↥(S ⊔ W) ≤ finrank (ZMod p) X :=
    Submodule.finrank_mono (sup_le hSX hWX)
  have hWeq : layerDim p m n j t = finrank (ZMod p) X - finrank (ZMod p) W := by
    by_cases h0 : j = 0
    · have hW0 : W = R (ZMod p) t := by simp only [W, below, if_pos h0]
      rw [hW0, layerDim, if_pos h0]
    · have hW0 : W = A (ZMod p) (j - 1) ⊔ R (ZMod p) t := by simp only [W, below, if_neg h0]
      rw [hW0, layerDim, if_neg h0]
  rw [hWeq]
  omega

end TheoremP
