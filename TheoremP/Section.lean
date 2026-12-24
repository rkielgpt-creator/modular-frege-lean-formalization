module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public section

/-!
# Linear algebra for paper §6: sections along a flag, and intersecting kernels

* `exists_flag_section`: for `π : X → Y` and an increasing chain `F_0 ≤ F_1 ≤ ⋯` in `X`,
  there is a linear `σ : Y → X` with `π σ y = y` on `π(F_k)` and `σ(π(F_s)) ⊆ F_s` for
  `s ≤ k`.  (Paper §6: "a linear section `σ` of the quotient map with
  `σ(I_{s,M}) ⊆ A_s` — lift a basis along the flag".)
* `finrank_le_iInf_ker`: `dim U ≤ dim ⋂_{i ∈ s} ker f_i + ∑_{i ∈ s} rank f_i`.
* `finrank_map_mkQ_add`: `dim (P + R)/R + dim (P ∩ R) = dim P`.

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Module Submodule

namespace TheoremP

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- One level: a linear `τ` lifting `π(F)` into `F`. -/
lemma exists_level_section (π : X →ₗ[K] Y) (F : Submodule K X) :
    ∃ τ : Y →ₗ[K] X, ∀ y ∈ F.map π, π (τ y) = y ∧ τ y ∈ F := by
  let f : F →ₗ[K] F.map π :=
    (π.domRestrict F).codRestrict (F.map π) (fun x => ⟨x, x.2, rfl⟩)
  have hf : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hf
  obtain ⟨C, hC⟩ := (F.map π).exists_isCompl
  refine ⟨F.subtype ∘ₗ g ∘ₗ (F.map π).projectionOnto C hC, fun y hy => ?_⟩
  have hp : (F.map π).projectionOnto C hC y = ⟨y, hy⟩ :=
    projectionOnto_apply_left hC ⟨y, hy⟩
  simp only [LinearMap.comp_apply, hp]
  refine ⟨?_, (g _).2⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)
  exact this

/-- **Section along a flag.** -/
theorem exists_flag_section (π : X →ₗ[K] Y) (F : ℕ → Submodule K X) (hF : Monotone F)
    (k : ℕ) :
    ∃ σ : Y →ₗ[K] X, (∀ y ∈ (F k).map π, π (σ y) = y) ∧
      ∀ s ≤ k, ∀ y ∈ (F s).map π, σ y ∈ F s := by
  induction k with
  | zero =>
    obtain ⟨τ, hτ⟩ := exists_level_section π (F 0)
    refine ⟨τ, fun y hy => (hτ y hy).1, fun s hs y hy => ?_⟩
    obtain rfl : s = 0 := by omega
    exact (hτ y hy).2
  | succ k ih =>
    obtain ⟨σ, hσ1, hσ2⟩ := ih
    obtain ⟨τ, hτ⟩ := exists_level_section π (F (k + 1))
    obtain ⟨C, hC⟩ := ((F k).map π).exists_isCompl
    set P := ((F k).map π).projection C hC with hPdef
    have hle : (F k).map π ≤ (F (k + 1)).map π := Submodule.map_mono (hF (Nat.le_succ k))
    have hPmem : ∀ y, P y ∈ (F k).map π := fun y => projection_apply_mem hC y
    refine ⟨σ ∘ₗ P + τ ∘ₗ (LinearMap.id - P), fun y hy => ?_, fun s hs y hy => ?_⟩
    · have h1 : y - P y ∈ (F (k + 1)).map π := Submodule.sub_mem _ hy (hle (hPmem y))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, hσ1 _ (hPmem y), (hτ _ h1).1]
      abel
    · rcases Nat.lt_or_ge s (k + 1) with hs' | hs'
      · have hyk : y ∈ (F k).map π := Submodule.map_mono (hF (by omega)) hy
        have hPy : P y = y := projection_apply_of_mem_left hC hyk
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, hPy, sub_self, map_zero, add_zero]
        exact hσ2 s (by omega) y hy
      · obtain rfl : s = k + 1 := by omega
        have h1 : y - P y ∈ (F (k + 1)).map π := Submodule.sub_mem _ hy (hle (hPmem y))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply]
        exact Submodule.add_mem _ (hF (Nat.le_succ k) (hσ2 k le_rfl _ (hPmem y)))
          (hτ _ h1).2

/-- `dim W ≤ dim (W ∩ ker f) + rank f`. -/
lemma finrank_le_inf_ker {Z : Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K X]
    (W : Submodule K X) (f : X →ₗ[K] Z) :
    finrank K W ≤ finrank K ↥(W ⊓ LinearMap.ker f) + finrank K (LinearMap.range f) := by
  have h := (f ∘ₗ W.subtype).finrank_range_add_finrank_ker
  have h1 : finrank K (LinearMap.range (f ∘ₗ W.subtype)) ≤ finrank K (LinearMap.range f) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h2 : finrank K (LinearMap.ker (f ∘ₗ W.subtype)) = finrank K ↥(W ⊓ LinearMap.ker f) := by
    rw [LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

/-- **Intersecting kernels.** `dim U ≤ dim ⋂_{i ∈ s} ker f_i + ∑_{i ∈ s} rank f_i`. -/
theorem finrank_le_iInf_ker [FiniteDimensional K X] {ι : Type*} (s : Finset ι)
    {Z : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (f : ∀ i, X →ₗ[K] Z i) :
    finrank K X ≤ finrank K ↥(⨅ i ∈ s, LinearMap.ker (f i)) +
      ∑ i ∈ s, finrank K (LinearMap.range (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (f i)) = ⊤ := by simp
    rw [this, finrank_top]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := finrank_le_inf_ker (⨅ i ∈ s, LinearMap.ker (f i)) (f a)
    have he : (⨅ i ∈ insert a s, LinearMap.ker (f i)) =
        (⨅ i ∈ s, LinearMap.ker (f i)) ⊓ LinearMap.ker (f a) := by
      rw [Finset.iInf_insert, inf_comm]
    rw [he]
    omega

/-- **Intersecting kernels inside a subspace.**
`dim W ≤ dim (W ∩ ⋂_{i ∈ s} ker f_i) + ∑_{i ∈ s} dim f_i(W)`. -/
theorem finrank_le_inf_iInf_ker [FiniteDimensional K X] (W : Submodule K X) {ι : Type*}
    (s : Finset ι) {Z : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    (f : ∀ i, X →ₗ[K] Z i) :
    finrank K W ≤ finrank K ↥(W ⊓ ⨅ i ∈ s, LinearMap.ker (f i)) +
      ∑ i ∈ s, finrank K ↥(W.map (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : W ⊓ (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (f i)) = W := by simp
    rw [this]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    set Ws := W ⊓ ⨅ i ∈ s, LinearMap.ker (f i)
    have h := (f a ∘ₗ Ws.subtype).finrank_range_add_finrank_ker
    have h1 : finrank K (LinearMap.range (f a ∘ₗ Ws.subtype)) ≤ finrank K ↥(W.map (f a)) := by
      apply Submodule.finrank_mono
      rw [LinearMap.range_comp, Submodule.range_subtype]
      exact Submodule.map_mono inf_le_left
    have h2 : finrank K (LinearMap.ker (f a ∘ₗ Ws.subtype)) =
        finrank K ↥(Ws ⊓ LinearMap.ker (f a)) := by
      rw [LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
    have he : W ⊓ (⨅ i ∈ insert a s, LinearMap.ker (f i)) = Ws ⊓ LinearMap.ker (f a) := by
      rw [Finset.iInf_insert, inf_comm (LinearMap.ker (f a)), ← inf_assoc]
    rw [he]
    have : finrank K Ws = finrank K (LinearMap.range (f a ∘ₗ Ws.subtype)) +
      finrank K (LinearMap.ker (f a ∘ₗ Ws.subtype)) := h.symm
    omega

/-- `dim (P + R)/R + dim (P ∩ R) = dim P`, for the image of `P` in `X/R`. -/
theorem finrank_map_mkQ_add [FiniteDimensional K X] (P R : Submodule K X) :
    finrank K ↥(P.map R.mkQ) + finrank K ↥(P ⊓ R) = finrank K P := by
  have h := (R.mkQ ∘ₗ P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

end TheoremP
