module

public import TheoremP.SubsetInversion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# The signed sum over bit completions (item 5 of the unrestricted 6d−9 port list, algebra)

`MixedTransfer.md`, "Subset inversion in the activation variable": "At a leaf missing a bit
the sum cancels by pairing the two values of that bit, also in characteristic two."

* `signed_cancel`: if `h U` depends only on `U ∩ S` for a proper subset `S ⊊ E`, then
  `∑ U ⊆ E, (-1)^(|E| - |U|) * h U = 0`.
* `signed_leaves`: for a family of leaves `λ` with revealed sets `rev λ ⊆ E` whose values
  depend only on the revealed bits, the signed sum of the leaf sums keeps exactly the leaves
  with every bit revealed.
* `c_leaves`: the same for the coefficient `c X f E` of `SubsetInversion`, when
  `f U = ∑ λ, L λ U` on the subsets of `E`.

No characteristic assumption.  Not here: the tree, its leaves and their truncation.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset
namespace TheoremP.SubsetInversion

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- A function which ignores one bit has zero signed sum. -/
theorem signed_cancel {E S : Finset ι} (hS : S ⊆ E) (hne : S ≠ E) (h : Finset ι → R)
    (hdep : ∀ U ⊆ E, h U = h (U ∩ S)) :
    ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * h U = 0 := by
  obtain ⟨e, heE, heS⟩ : ∃ e ∈ E, e ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hne (subset_antisymm hS hcon)
  obtain ⟨E', he', rfl⟩ : ∃ E', e ∉ E' ∧ E = insert e E' :=
    ⟨E.erase e, notMem_erase e E, (insert_erase heE).symm⟩
  rw [sum_powerset_insert he', ← sum_add_distrib]
  refine sum_eq_zero fun U hU => ?_
  rw [mem_powerset] at hU
  have heU : e ∉ U := fun h' => he' (hU h')
  have hUE : U ⊆ insert e E' := hU.trans (subset_insert e E')
  have hle : U.card ≤ E'.card := card_le_card hU
  have h1 : h (insert e U) = h U := by
    rw [hdep _ (insert_subset heE hUE), hdep U hUE]
    congr 1
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxS⟩
      · exact absurd hxS heS
      · exact ⟨hx, hxS⟩
    · exact fun hx => ⟨Or.inr hx.1, hx.2⟩
  rw [h1, card_insert_of_notMem heU, card_insert_of_notMem he',
    show E'.card + 1 - U.card = (E'.card + 1 - (U.card + 1)) + 1 by omega, pow_succ]
  ring

/-- **Leaves with an unrevealed bit cancel.** -/
theorem signed_leaves {Λ : Type*} (leaves : Finset Λ) (E : Finset ι) (rev : Λ → Finset ι)
    (L : Λ → Finset ι → R) (hrev : ∀ l ∈ leaves, rev l ⊆ E)
    (hdep : ∀ l ∈ leaves, ∀ U ⊆ E, L l U = L l (U ∩ rev l)) :
    ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * ∑ l ∈ leaves, L l U =
      ∑ l ∈ leaves.filter (fun l => rev l = E),
        ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * L l U := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun l hl => ?_
  split_ifs with h
  · rfl
  · exact signed_cancel (hrev l hl) h (L l) (hdep l hl)

/-- The coefficient `c X f E` computed from the leaves with every bit revealed. -/
theorem c_leaves {Λ : Type*} (X : Finset ι → R) (leaves : Finset Λ) (E : Finset ι)
    (rev : Λ → Finset ι) (L : Λ → Finset ι → R) (f : Finset ι → R)
    (hf : ∀ U ⊆ E, f U = ∑ l ∈ leaves, L l U) (hrev : ∀ l ∈ leaves, rev l ⊆ E)
    (hdep : ∀ l ∈ leaves, ∀ U ⊆ E, L l U = L l (U ∩ rev l)) :
    c X f E = X E * ∑ l ∈ leaves.filter (fun l => rev l = E),
      ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * L l U := by
  rw [c_congr (g := fun U => ∑ l ∈ leaves, L l U) hf, c, signed_leaves leaves E rev L hrev hdep]

end TheoremP.SubsetInversion
