module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The two subset inversions (item 6 of the unrestricted 6d−9 port list, exact part)

`audits/unrestricted-6d9-audit.md` §3 and `audits/unrestricted-6d9-audit-2.md` §3, item 6.
Pure algebra: `R` is a commutative ring, `X : Finset ι → R` is multiplicative for unions
(`X (V ∪ W) = X V * X W`), and `f V = X V * f V` for every `V`.  With

  `c f E = X E * ∑ U ⊆ E, (-1)^(|E| - |U|) * f U`

* `alt_interval`: `∑ V with U ⊆ V ⊆ T, (-1)^(|T| - |V|) = if U = T then 1 else 0`.
* `first_inversion`: `X V * ∑ E ⊆ V, c f E = f V`.
* `second_inversion`: `X T * ∑ V ⊆ T, (-1)^(|T| - |V|) * (f V * g V)
    = ∑ (E, E') with E ∪ E' = T, c f E * c g E'`.

* `c_union`, `sum_c_union`: the union law `u = f + g - f g` on every `V ⊆ T` gives
  `c_u(T) = c_f(T) + c_g(T) - ∑_{E ∪ E' = T} c_f(E) c_g(E')`.

Not here: the congruences (`≡` at a level), the truncation `a_F(E)` and `g_F`; those belong
to the port.  Nothing here mentions the board; the matching monomials satisfy the hypotheses.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace TheoremP.SubsetInversion

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- The alternating sum over an interval of the Boolean lattice. -/
theorem alt_interval {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ V ∈ T.powerset.filter (U ⊆ ·), (-1 : R) ^ (T.card - V.card) = if U = T then 1 else 0 := by
  have key : ∑ V ∈ T.powerset.filter (U ⊆ ·), (-1 : R) ^ (T.card - V.card) =
      ∑ W ∈ (T \ U).powerset, (-1 : R) ^ W.card := by
    refine sum_nbij' (fun V => T \ V) (fun W => T \ W) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      rw [mem_filter, mem_powerset] at hV
      exact mem_powerset.mpr (sdiff_subset_sdiff (subset_refl T) hV.2)
    · intro W hW
      rw [mem_powerset] at hW
      rw [mem_filter, mem_powerset]
      refine ⟨sdiff_subset, fun x hx => mem_sdiff.mpr ⟨hUT hx, fun h => ?_⟩⟩
      exact (mem_sdiff.mp (hW h)).2 hx
    · intro V hV
      rw [mem_filter, mem_powerset] at hV
      exact Finset.sdiff_sdiff_eq_self hV.1
    · intro W hW
      rw [mem_powerset] at hW
      exact Finset.sdiff_sdiff_eq_self (hW.trans sdiff_subset)
    · intro V hV
      rw [mem_filter, mem_powerset] at hV
      rw [card_sdiff_of_subset hV.1]
  have hZ := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := T \ U))
  push_cast at hZ
  rw [key, hZ]
  by_cases h : U = T
  · simp [h]
  · rw [if_neg h, if_neg]
    rw [sdiff_eq_empty_iff_subset]
    exact fun h' => h (subset_antisymm hUT h')

variable (X : Finset ι → R)

/-- The Möbius coefficient. -/
def c (f : Finset ι → R) (E : Finset ι) : R :=
  X E * ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * f U

variable {X}

/-- Plain inversion: `∑ E ⊆ V, ∑ U ⊆ E, (-1)^(|E|-|U|) f U = f V`. -/
theorem plain_inversion (f : Finset ι → R) (V : Finset ι) :
    ∑ E ∈ V.powerset, ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * f U = f V := by
  have h1 : ∑ E ∈ V.powerset, ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * f U =
      ∑ U ∈ V.powerset, ∑ E ∈ V.powerset.filter (U ⊆ ·), (-1 : R) ^ (E.card - U.card) * f U := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_sigma, mem_powerset, mem_filter] <;> intros <;> try tauto
  rw [h1]
  have h2 : ∀ U ∈ V.powerset, ∑ E ∈ V.powerset.filter (U ⊆ ·), (-1 : R) ^ (E.card - U.card) * f U
      = if U = V then f V else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    have hpar : ∀ E ∈ V.powerset.filter (U ⊆ ·),
        (-1 : R) ^ (E.card - U.card) * f U = (-1 : R) ^ (V.card - U.card) *
          ((-1 : R) ^ (V.card - E.card) * f U) := by
      intro E hE
      rw [mem_filter, mem_powerset] at hE
      have h1 := card_le_card hE.1
      have h2 := card_le_card hE.2
      rw [← mul_assoc, ← pow_add]
      have : V.card - U.card + (V.card - E.card) = (E.card - U.card) + 2 * (V.card - E.card) := by
        omega
      rw [this, pow_add, pow_mul]
      simp
    rw [sum_congr rfl hpar, ← mul_sum, ← sum_mul, alt_interval hU]
    by_cases h : U = V
    · simp [h]
    · simp [h]
  rw [sum_congr rfl h2, sum_ite_eq' V.powerset V (fun _ => f V), if_pos (mem_powerset.mpr (Finset.Subset.refl V))]

/-- **First inversion.** -/
theorem first_inversion (hX : ∀ V W, X (V ∪ W) = X V * X W) (f : Finset ι → R)
    (V : Finset ι) : X V * ∑ E ∈ V.powerset, c X f E = X V * f V := by
  have : ∀ E ∈ V.powerset, X V * c X f E =
      X V * ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * f U := by
    intro E hE
    rw [mem_powerset] at hE
    rw [c, ← mul_assoc, ← hX, union_eq_left.mpr hE]
  rw [mul_sum, sum_congr rfl this, ← mul_sum, plain_inversion]

/-- The plain coefficient, without the factor `X E`. -/
def coef (f : Finset ι → R) (E : Finset ι) : R :=
  ∑ U ∈ E.powerset, (-1 : R) ^ (E.card - U.card) * f U

lemma c_eq (f : Finset ι → R) (E : Finset ι) : c X f E = X E * coef f E := rfl

lemma sum_powerset_sub {V T : Finset ι} (hV : V ⊆ T) (a : Finset ι → R) :
    ∑ E ∈ V.powerset, a E = ∑ E ∈ T.powerset, if E ⊆ V then a E else 0 := by
  rw [← sum_filter]
  congr 1
  ext E
  simp only [mem_powerset, mem_filter]
  exact ⟨fun h => ⟨h.trans hV, h⟩, fun h => h.2⟩

/-- The second inversion before multiplying by `X`. -/
theorem plain_second (f g : Finset ι → R) (T : Finset ι) :
    ∑ V ∈ T.powerset, (-1 : R) ^ (T.card - V.card) * (f V * g V) =
      ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p => p.1 ∪ p.2 = T),
        coef f p.1 * coef g p.2 := by
  have h1 : ∀ V ∈ T.powerset, (-1 : R) ^ (T.card - V.card) * (f V * g V) =
      ∑ E ∈ T.powerset, ∑ E' ∈ T.powerset, (-1 : R) ^ (T.card - V.card) *
        ((if E ⊆ V then coef f E else 0) * (if E' ⊆ V then coef g E' else 0)) := by
    intro V hV
    rw [mem_powerset] at hV
    have hf : f V = ∑ E ∈ T.powerset, if E ⊆ V then coef f E else 0 := by
      rw [← sum_powerset_sub hV]; exact (plain_inversion f V).symm
    have hg : g V = ∑ E ∈ T.powerset, if E ⊆ V then coef g E else 0 := by
      rw [← sum_powerset_sub hV]; exact (plain_inversion g V).symm
    conv_lhs => rw [hf, hg, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun E _ => by rw [mul_sum]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ E ∈ T.powerset, ∑ V ∈ T.powerset, ∑ E' ∈ T.powerset,
      (-1 : R) ^ (T.card - V.card) *
        ((if E ⊆ V then coef f E else 0) * (if E' ⊆ V then coef g E' else 0)) =
      ∑ E' ∈ T.powerset, if E ∪ E' = T then coef f E * coef g E' else 0 := by
    intro E hE
    rw [sum_comm]
    refine sum_congr rfl fun E' hE' => ?_
    rw [mem_powerset] at hE hE'
    have h3 : ∀ V ∈ T.powerset, (-1 : R) ^ (T.card - V.card) *
        ((if E ⊆ V then coef f E else 0) * (if E' ⊆ V then coef g E' else 0)) =
        if E ∪ E' ⊆ V then (-1 : R) ^ (T.card - V.card) * (coef f E * coef g E') else 0 := by
      intro V _
      by_cases a : E ⊆ V <;> by_cases b : E' ⊆ V
      · rw [if_pos a, if_pos b, if_pos (union_subset a b)]
      · rw [if_neg b, mul_zero, mul_zero, if_neg (fun h => b (subset_union_right.trans h))]
      · rw [if_neg a, zero_mul, mul_zero, if_neg (fun h => a (subset_union_left.trans h))]
      · rw [if_neg a, zero_mul, mul_zero, if_neg (fun h => a (subset_union_left.trans h))]
    rw [sum_congr rfl h3, ← sum_filter, ← sum_mul, alt_interval (union_subset hE hE')]
    split_ifs <;> simp
  rw [sum_congr rfl h2, sum_filter, sum_product]

/-- **Second inversion.** -/
theorem second_inversion (hX : ∀ V W, X (V ∪ W) = X V * X W) (f g : Finset ι → R)
    (T : Finset ι) :
    X T * ∑ V ∈ T.powerset, (-1 : R) ^ (T.card - V.card) * (f V * g V) =
      ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p => p.1 ∪ p.2 = T),
        c X f p.1 * c X g p.2 := by
  rw [plain_second, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [c_eq, c_eq, ← hp.2, hX]
  ring

/-! ### The union law on the coefficients -/

lemma c_add (f g : Finset ι → R) (E : Finset ι) : c X (f + g) E = c X f E + c X g E := by
  simp only [c, Pi.add_apply, mul_add, sum_add_distrib]

lemma c_sub (f g : Finset ι → R) (E : Finset ι) : c X (f - g) E = c X f E - c X g E := by
  simp only [c, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma c_congr {f g : Finset ι → R} {E : Finset ι} (h : ∀ U ⊆ E, f U = g U) :
    c X f E = c X g E := by
  unfold c
  congr 1
  exact sum_congr rfl fun U hU => by rw [h U (mem_powerset.mp hU)]

/-- **The union law on the coefficients.**  If `u V = f V + g V - f V * g V` for every
`V ⊆ T`, then `c_u(T) = c_f(T) + c_g(T) - ∑_{E ∪ E' = T} c_f(E) c_g(E')`. -/
theorem c_union (hX : ∀ V W, X (V ∪ W) = X V * X W) {f g u : Finset ι → R} {T : Finset ι}
    (hu : ∀ V ⊆ T, u V = f V + g V - f V * g V) :
    c X u T = c X f T + c X g T -
      ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p => p.1 ∪ p.2 = T),
        c X f p.1 * c X g p.2 := by
  rw [c_congr (g := f + g - fun V => f V * g V) (fun V hV => by simpa using hu V hV),
    c_sub, c_add, ← second_inversion hX]
  rfl

/-- The union law summed over a family of sets: the low polynomial of the union is the sum
of the two low polynomials minus the products whose union lies in the family. -/
theorem sum_c_union (hX : ∀ V W, X (V ∪ W) = X V * X W) {f g u : Finset ι → R}
    (𝒯 : Finset (Finset ι)) (hu : ∀ T ∈ 𝒯, ∀ V ⊆ T, u V = f V + g V - f V * g V) :
    ∑ T ∈ 𝒯, c X u T = ∑ T ∈ 𝒯, c X f T + ∑ T ∈ 𝒯, c X g T -
      ∑ T ∈ 𝒯, ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p => p.1 ∪ p.2 = T),
        c X f p.1 * c X g p.2 := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun T hT => c_union hX (hu T hT)

/-- Every coefficient carries its own monomial: `X E * c(E) = c(E)` when `X` is
multiplicative. -/
lemma X_mul_c (hX : ∀ V W, X (V ∪ W) = X V * X W) (f : Finset ι → R) (E : Finset ι) :
    X E * c X f E = c X f E := by
  rw [c, ← mul_assoc, ← hX, union_self]

end TheoremP.SubsetInversion
