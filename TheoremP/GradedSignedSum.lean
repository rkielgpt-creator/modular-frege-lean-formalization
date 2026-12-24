module

public import TheoremP.GradedUnionLaw
public import TheoremP.SignedSum

@[expose] public section

/-!
# The signed sum as a congruence (item 5 of the unrestricted 6d−9 port list, level form)

`MixedTransfer.md`: "The joint comparison computes this quantity modulo R_{12h} by the
corresponding signed leaf sum.  At a leaf missing a bit the sum cancels …"

* `c_leaves_level`: if `f U ≡ ∑ l, L l U` at level `ℓ` for every `U ⊆ S` (the joint
  comparison) and each leaf value depends only on its revealed bits, then
  `c X f S ≡ X S * ∑ over the leaves with every bit revealed of their signed sums` at level
  `ℓ + |S|`.
* `c_low_level`: if moreover that signed leaf sum is congruent to a polynomial `a` at level
  `ℓ₂`, then `c X f S ≡ a` at level `max`.  This is the hypothesis `hf` of `g_union`.

Not here: the joint tree and its comparison with the individual trees (items 2–4).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
set_option linter.unusedSectionVars false
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset TheoremP.SubsetInversion
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq ι] {E : System p σ V} {v : V} {X : Finset ι → Poly p σ}

/-- **Leaves with an unrevealed bit cancel, as a congruence.** -/
theorem c_leaves_level (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {Λ : Type}
    (leaves : Finset Λ) (S : Finset ι) (rev : Λ → Finset ι) (L : Λ → Finset ι → Poly p σ)
    (f : Finset ι → Poly p σ) {ℓ : ℕ}
    (hf : ∀ U ⊆ S, ZeroAt E v ℓ (f U - ∑ l ∈ leaves, L l U))
    (hrev : ∀ l ∈ leaves, rev l ⊆ S)
    (hdep : ∀ l ∈ leaves, ∀ U ⊆ S, L l U = L l (U ∩ rev l)) :
    ZeroAt E v (ℓ + S.card) (c X f S - X S * ∑ l ∈ leaves.filter (fun l => rev l = S),
      ∑ U ∈ S.powerset, (-1 : Poly p σ) ^ (S.card - U.card) * L l U) := by
  have h := c_level (X := X) hdeg (f := f - fun U => ∑ l ∈ leaves, L l U) hf
  rw [c_sub, c_leaves X leaves S rev L (fun U => ∑ l ∈ leaves, L l U) (fun _ _ => rfl)
    hrev hdep] at h
  exact h

/-- The coefficient is congruent to its low replacement. -/
theorem c_low_level (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {Λ : Type}
    (leaves : Finset Λ) (S : Finset ι) (rev : Λ → Finset ι) (L : Λ → Finset ι → Poly p σ)
    (f : Finset ι → Poly p σ) (a : Poly p σ) {ℓ ℓ₂ ℓ' : ℕ}
    (hf : ∀ U ⊆ S, ZeroAt E v ℓ (f U - ∑ l ∈ leaves, L l U))
    (hrev : ∀ l ∈ leaves, rev l ⊆ S)
    (hdep : ∀ l ∈ leaves, ∀ U ⊆ S, L l U = L l (U ∩ rev l))
    (ha : ZeroAt E v ℓ₂ (X S * (∑ l ∈ leaves.filter (fun l => rev l = S),
      ∑ U ∈ S.powerset, (-1 : Poly p σ) ^ (S.card - U.card) * L l U) - a))
    (h1 : ℓ + S.card ≤ ℓ') (h2 : ℓ₂ ≤ ℓ') : ZeroAt E v ℓ' (c X f S - a) := by
  have h := ((c_leaves_level hdeg leaves S rev L f hf hrev hdep).up h1).add (ha.up h2)
  rwa [sub_add_sub_cancel] at h

end TheoremP.Graded
