module

public import TheoremP.GradedZero
public import TheoremP.SubsetInversion

@[expose] public section

/-!
# The union law after the second subset inversion, as a congruence
(item 6 of the unrestricted 6d−9 port list, level part)

`MixedTransfer.md`, "Subset inversion in the activation variable"; the statement list is
`audits/unrestricted-6d9-audit-2.md` §3.  Setting of `GradedZero.lean`: `ZeroAt E v i f`
means `E.ev f v ∈ E.R i`.  `X : Finset ι → Poly p σ` is multiplicative for unions with
`deg X T ≤ |T|`, and `c X f E = X E * ∑ U ⊆ E, (-1)^(|E|-|U|) f U` (`SubsetInversion`).

* `c_level`: if `f V ≡ 0` at level `ℓ` for every `V ⊆ T`, then `c X f T ≡ 0` at `ℓ + |T|`.
* `c_union_level`: if `u V ≡ f V + g V - f V * g V` at level `ℓ` for every `V ⊆ T`, then
  `c_u(T) ≡ c_f(T) + c_g(T) - ∑_{E ∪ E' = T} c_f(E) c_g(E')` at level `ℓ + |T|`.
* `mul_replace`: `c ≡ a`, `c' ≡ a'` at level `ℓ'` with degrees `≤ δ` give `c c' ≡ a a'` at
  level `ℓ' + δ`.
* `union_low`: the same law for the replacements `a` of the coefficients `c`, and
  `sum_union_low`: summed over a family of sets.

* `regroup`, `g_union`: **`g_u ≡ g_f + g_g - g_f * g_g`** for `g_x = ∑_{E ∈ 𝒟} a_x(E)`, with
  the cutoff and the vanishing of incompatible products as hypotheses.

Not here: that the tree polynomials satisfy the hypotheses (items 2–5 of the list): the
tree union identity, `c ≡ a`, the cutoff `a_F(E) = 0` outside the small sets, and that
products with a union outside the family vanish.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
set_option linter.unusedSectionVars false
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset TheoremP.SubsetInversion
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq ι] {E : System p σ V} {v : V} {X : Finset ι → Poly p σ}

lemma sign_degree (k : ℕ) : ((-1 : Poly p σ) ^ k).totalDegree ≤ 0 := by
  have : (-1 : Poly p σ) ^ k = C ((-1) ^ k) := by simp
  rw [this, totalDegree_C]

/-- The coefficient of a family which vanishes at level `ℓ`. -/
theorem c_level (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f : Finset ι → Poly p σ}
    {T : Finset ι} {ℓ : ℕ} (h : ∀ U ⊆ T, ZeroAt E v ℓ (f U)) :
    ZeroAt E v (ℓ + T.card) (c X f T) := by
  unfold c
  refine ZeroAt.left (ZeroAt.sum fun U hU => ?_) (hdeg T) le_rfl
  exact (h U (mem_powerset.mp hU)).left (sign_degree _) le_rfl

/-- **The union law on the coefficients, as a congruence.** -/
theorem c_union_level (hX : ∀ V W, X (V ∪ W) = X V * X W)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u : Finset ι → Poly p σ} {T : Finset ι}
    {ℓ : ℕ} (hu : ∀ U ⊆ T, ZeroAt E v ℓ (u U - (f U + g U - f U * g U))) :
    ZeroAt E v (ℓ + T.card) (c X u T - (c X f T + c X g T -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        c X f q.1 * c X g q.2)) := by
  have e : c X u T - (c X f T + c X g T -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        c X f q.1 * c X g q.2) = c X (u - fun U => f U + g U - f U * g U) T := by
    rw [c_sub, c_union hX (u := fun U => f U + g U - f U * g U) (fun _ _ => rfl)]
  rw [e]
  exact c_level hdeg hu

/-- Replacing both factors of a product. -/
theorem mul_replace {c₁ c₂ a₁ a₂ : Poly p σ} {ℓ δ : ℕ} (h1 : ZeroAt E v ℓ (c₁ - a₁))
    (h2 : ZeroAt E v ℓ (c₂ - a₂)) (d1 : c₂.totalDegree ≤ δ) (d2 : a₁.totalDegree ≤ δ) :
    ZeroAt E v (ℓ + δ) (c₁ * c₂ - a₁ * a₂) := by
  have e : c₁ * c₂ - a₁ * a₂ = (c₁ - a₁) * c₂ + a₁ * (c₂ - a₂) := by ring
  rw [e]
  exact (h1.right d1 le_rfl).add (h2.left d2 le_rfl)

/-- **The union law for the low replacements.**  If `u ≡ f + g - f g` at level `ℓ` on every
subset of `T`, and `c ≡ a` at level `ℓ'` for the three families on every subset of `T`,
with degrees at most `δ`, then
`a_u(T) ≡ a_f(T) + a_g(T) - ∑_{E ∪ E' = T} a_f(E) a_g(E')` at level `L`. -/
theorem union_low (hX : ∀ V W, X (V ∪ W) = X V * X W)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    {T : Finset ι} {ℓ ℓ' δ L : ℕ}
    (hu : ∀ U ⊆ T, ZeroAt E v ℓ (u U - (f U + g U - f U * g U)))
    (hf : ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ U ⊆ T, (c X g U).totalDegree ≤ δ) (df : ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L) :
    ZeroAt E v L (au T - (af T + ag T -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        af q.1 * ag q.2)) := by
  have h0 := (c_union_level hX hdeg hu).up hL1
  have hle : ℓ' ≤ L := (Nat.le_add_right _ _).trans hL2
  have hprod : ZeroAt E v L
      (∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        (c X f q.1 * c X g q.2 - af q.1 * ag q.2)) := by
    refine ZeroAt.sum fun q hq => ?_
    rw [mem_filter, mem_product, mem_powerset, mem_powerset] at hq
    exact (mul_replace (hf _ hq.1.1) (hg _ hq.1.2) (dg _ hq.1.2) (df _ hq.1.1)).up hL2
  have hT : T ⊆ T := Finset.Subset.refl T
  have h1 := ((hf T hT).up hle).add ((hg T hT).up hle)
  have h2 := (h0.sub (hau.up hle)).add (h1.sub hprod)
  have e : c X u T - (c X f T + c X g T -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          c X f q.1 * c X g q.2) - (c X u T - au T) +
      (c X f T - af T + (c X g T - ag T) -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          (c X f q.1 * c X g q.2 - af q.1 * ag q.2)) =
      au T - (af T + ag T -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          af q.1 * ag q.2) := by
    rw [sum_sub_distrib]; ring
  rwa [e] at h2

/-- The union law for the low polynomials, summed over a family of sets. -/
theorem sum_union_low (hX : ∀ V W, X (V ∪ W) = X V * X W)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    (𝒯 : Finset (Finset ι)) {ℓ ℓ' δ L : ℕ}
    (hu : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ (u U - (f U + g U - f U * g U)))
    (hf : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ∀ T ∈ 𝒯, ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ T ∈ 𝒯, ∀ U ⊆ T, (c X g U).totalDegree ≤ δ)
    (df : ∀ T ∈ 𝒯, ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ∀ T ∈ 𝒯, ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L) :
    ZeroAt E v L (∑ T ∈ 𝒯, au T - (∑ T ∈ 𝒯, af T + ∑ T ∈ 𝒯, ag T -
      ∑ T ∈ 𝒯, ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        af q.1 * ag q.2)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact ZeroAt.sum fun T hT => union_low hX hdeg (hu T hT) (hf T hT) (hg T hT) (hau T hT)
    (dg T hT) (df T hT) (hL1 T hT) hL2

/-- Regrouping the double sum: pairs of small sets by their union. -/
theorem regroup {M : Type*} [AddCommMonoid M] (𝒟 𝒯 : Finset (Finset ι))
    (F : Finset ι → Finset ι → M) (hF : ∀ A B, A ∉ 𝒟 ∨ B ∉ 𝒟 → F A B = 0) :
    ∑ T ∈ 𝒯, ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T), F q.1 q.2 =
      ∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => q.1 ∪ q.2 ∈ 𝒯), F q.1 q.2 := by
  have h1 : ∀ T ∈ 𝒯,
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T), F q.1 q.2 =
      ∑ q ∈ ((𝒟 ×ˢ 𝒟).filter (fun q => q.1 ∪ q.2 ∈ 𝒯)).filter (fun q => q.1 ∪ q.2 = T),
        F q.1 q.2 := by
    intro T hT
    symm
    refine sum_subset ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_product, mem_powerset] at hq ⊢
      exact ⟨⟨hq.2 ▸ subset_union_left, hq.2 ▸ subset_union_right⟩, hq.2⟩
    · intro q hq hnq
      simp only [mem_filter, mem_product, mem_powerset] at hq hnq
      refine hF _ _ ?_
      by_contra hcon
      push Not at hcon
      exact hnq ⟨⟨⟨hcon.1, hcon.2⟩, hq.2 ▸ hT⟩, hq.2⟩
  rw [sum_congr rfl h1]
  exact sum_fiberwise_of_maps_to (fun q hq => (mem_filter.mp hq).2) _

/-- **The union law for the low polynomials** `g_x = ∑_{E ∈ 𝒟} a_x(E)`:
`g_u ≡ g_f + g_g - g_f * g_g`.  `𝒟` is the family of small sets, `𝒯 ⊇ 𝒟` the family of
sets where the tree identities hold; the `a`'s vanish outside `𝒟`, and a product
`a_f(E) a_g(E')` whose union is not in `𝒯` is `≡ 0`. -/
theorem g_union (hX : ∀ V W, X (V ∪ W) = X V * X W)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    (𝒟 𝒯 : Finset (Finset ι)) (hsub : 𝒟 ⊆ 𝒯) {ℓ ℓ' δ L : ℕ}
    (hu : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ (u U - (f U + g U - f U * g U)))
    (hf : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ∀ T ∈ 𝒯, ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ T ∈ 𝒯, ∀ U ⊆ T, (c X g U).totalDegree ≤ δ)
    (df : ∀ T ∈ 𝒯, ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ∀ T ∈ 𝒯, ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L)
    (zf : ∀ A, A ∉ 𝒟 → af A = 0) (zg : ∀ A, A ∉ 𝒟 → ag A = 0) (zu : ∀ A, A ∉ 𝒟 → au A = 0)
    (hout : ∀ A ∈ 𝒟, ∀ B ∈ 𝒟, A ∪ B ∉ 𝒯 → ZeroAt E v L (af A * ag B)) :
    ZeroAt E v L (∑ A ∈ 𝒟, au A -
      (∑ A ∈ 𝒟, af A + ∑ A ∈ 𝒟, ag A - (∑ A ∈ 𝒟, af A) * ∑ A ∈ 𝒟, ag A)) := by
  have h0 := sum_union_low hX hdeg 𝒯 hu hf hg hau dg df hL1 hL2
  rw [regroup 𝒟 𝒯 (fun A B => af A * ag B) (by
      rintro A B (h | h)
      · simp [zf A h]
      · simp [zg B h]),
    ← sum_subset hsub (fun A _ h => zu A h), ← sum_subset hsub (fun A _ h => zf A h),
    ← sum_subset hsub (fun A _ h => zg A h)] at h0
  have hsplit : (∑ A ∈ 𝒟, af A) * ∑ A ∈ 𝒟, ag A =
      ∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2 +
      ∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => ¬ q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2 := by
    rw [sum_filter_add_sum_filter_not, sum_mul_sum, sum_product]
  have hrest : ZeroAt E v L
      (∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => ¬ q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2) := by
    refine ZeroAt.sum fun q hq => ?_
    rw [mem_filter, mem_product] at hq
    exact hout _ hq.1.1 _ hq.1.2 hq.2
  have h1 := h0.add hrest
  rw [hsplit]
  have e : ∀ a b c s1 s2 : Poly p σ, a - (b + c - s1) + s2 = a - (b + c - (s1 + s2)) := by
    intros; ring
  rwa [e] at h1

end TheoremP.Graded
