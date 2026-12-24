module

public import TheoremP.GradedZero
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Booleanisation (item 7 of the unrestricted 6d−9 port list)

`audits/unrestricted-6d9-audit-2.md` §3, item 7: "Y = g^{p−1}, Y ≡ g".  In the graded
setting on main (`ZeroAt E v i f` means `E.ev f v ∈ E.R i`):

* `ZeroAt.pow_sub`: if `g * g - g ≡ 0` at level `ℓ` and `deg g ≤ μ`, then
  `g ^ (n+1) - g ≡ 0` at level `ℓ + n * μ`.
* `booleanise`: hence `g ^ (p-1) - g ≡ 0` at level `ℓ + (p-2) * μ`.
* `pow_pred_boolean`: `g ^ (p-1)` takes values in `{0, 1}` at **every** point (Fermat), so
  it is Boolean on the whole cube, for any `g`.
* `idem_of_union`: the union law with both families equal gives `g * g ≡ g`.
* `pow_pred_degree`: `deg g ^ (p-1) ≤ (p-1) * deg g`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
set_option linter.unusedSectionVars false
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset
variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {v : V}

/-- Powers of an idempotent-up-to-level polynomial. -/
theorem ZeroAt.pow_sub {g : Poly p σ} {ℓ μ : ℕ} (hg : ZeroAt E v ℓ (g * g - g))
    (hd : g.totalDegree ≤ μ) (n : ℕ) : ZeroAt E v (ℓ + n * μ) (g ^ (n+1) - g) := by
  induction n with
  | zero =>
    have := hg.sub hg
    rw [sub_self] at this
    simpa using this
  | succ n ih =>
    have h1 : ZeroAt E v (ℓ + (n+1) * μ) (g * (g ^ (n+1) - g)) :=
      ih.left hd (by rw [Nat.add_mul, one_mul, add_assoc])
    have h2 : ZeroAt E v (ℓ + (n+1) * μ) (g * g - g) := hg.up (Nat.le_add_right _ _)
    have h3 := h1.add h2
    have e : g * (g ^ (n+1) - g) + (g * g - g) = g ^ (n+1+1) - g := by ring
    rwa [e] at h3

/-- **Booleanisation.**  `Y = g ^ (p-1)` agrees with `g` at level `ℓ + (p-2) μ`. -/
theorem booleanise {g : Poly p σ} {ℓ μ : ℕ} (hg : ZeroAt E v ℓ (g * g - g))
    (hd : g.totalDegree ≤ μ) (hp : 3 ≤ p) : ZeroAt E v (ℓ + (p-2) * μ) (g ^ (p-1) - g) := by
  have := hg.pow_sub hd (p-2)
  rwa [show p - 2 + 1 = p - 1 by omega] at this

/-- `g ^ (p-1)` is Boolean at every point. -/
theorem pow_pred_boolean (g : Poly p σ) (u : σ → ZMod p) :
    eval u (g ^ (p-1) * g ^ (p-1) - g ^ (p-1)) = 0 := by
  rw [map_sub, map_mul, map_pow]
  by_cases h : eval u g = 0
  · have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    rw [h, zero_pow hp]; ring
  · rw [ZMod.pow_card_sub_one_eq_one h]; ring

/-- Its degree. -/
theorem pow_pred_degree (g : Poly p σ) : (g ^ (p-1)).totalDegree ≤ (p-1) * g.totalDegree :=
  totalDegree_pow g (p-1)

/-- The same as a congruence, at every level. -/
theorem pow_pred_cube {i : ℕ} (g : Poly p σ) :
    ZeroAt E v i (g ^ (p-1) * g ^ (p-1) - g ^ (p-1)) :=
  ZeroAt.cube fun u _ => pow_pred_boolean g u

/-- Idempotence from the union law with both families equal: if
`g ≡ g + g - g * g` then `g * g ≡ g`. -/
theorem idem_of_union {g : Poly p σ} {ℓ : ℕ} (h : ZeroAt E v ℓ (g - (g + g - g * g))) :
    ZeroAt E v ℓ (g * g - g) := by
  have e : g - (g + g - g * g) = g * g - g := by ring
  rwa [e] at h

end TheoremP.Graded
