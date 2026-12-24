module

public import TheoremP.OntoEval
public import TheoremP.Unconditional
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Theorem B at general surplus: Theorem B⁺'s parameter count

EVERY-SURPLUS.md §4, Theorem B⁺.  For surplus `B`, let `q = p^{v_p(B)}`, `u = B/q`,
`n′ = ⌊N/u⌋`.  Onto-FPHP^{N+B}_N is `u` block copies of onto-FPHP^{n′+q}_{n′} plus
`ρ = N − u n′` reserved pairs: `u(n′+q) + ρ = N + B` pigeons and `u n′ + ρ = N` holes.
So an onto evaluation of onto-FPHP^{n′+q}_{n′} through `D` gives one of onto-FPHP^{N+B}_N
through `D` (Lemma B, `OEval.blocks`), and Proposition W gives the bound.

* `OEval.reindex`: an onto evaluation moved along bijections of pigeons and of holes
  (Theorem C, `k = 1`).
* `OntoEvalFamily p N₀ Dq`: **the explicit hypothesis.**  For every `q = p^a` (`a ≥ 1`) and
  every `n ≥ N₀` with `q⁵ ≤ n`, onto-FPHP^{n+q}_n has an onto evaluation through `Dq n q`.
  This is Proposition D′ (ONTO.md §2 with EVERY-SURPLUS.md §4's parameters
  `L = ⌊q/2⌋`, `τ = 1/(D log n)`, design degree `q − 1`, `D_q = ⌊√(q/(5 ln n ln ln n))⌋`).
  The design it needs is Riis's on the `(s+q) × s` board at `q = p^a`, which is
  `RiisDesign` and is proved (`riisDesign`); what is not in Lean is the parametric form of
  the caps and Plancherel estimates at these `(L, τ, D)` for `q` as small as polylogarithmic.
* `theoremBplus`: Theorem B⁺ from `OntoEvalFamily`, for onto-FPHP on `Fin (N+B)` and `Fin N`,
  any `B` with `p ∣ B`, under `N₀ ≤ ⌊N/u⌋`, `q⁵ ≤ ⌊N/u⌋` and room `≤ Dq ⌊N/u⌋ q`.
* `theoremBplus_unconditional`: the same reduction with Theorem P's evaluation (no
  hypothesis): for large `n` there is `p^k ≥ n^{3/16}` such that for every `u` and every
  `N ≥ u n`, onto-FPHP^{N + u p^k}_N needs size `> 2^r` once room `≤ ⌊n^γ⌋`.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset Subst

/-- An onto evaluation moved along bijections of pigeons and holes (Theorem C, `k = 1`). -/
def OEval.reindex {p : ℕ} [Fact p.Prime] {P H P' H' : Type} [Fintype P] [Fintype H]
    [Fintype P'] [Fintype H'] {D : ℕ} (E : OEval p P H D) (e : P' ≃ P) (f : H' ≃ H)
    (hD : 2 ≤ D) : OEval p P' H' D where
  V := E.V
  U := E.U
  A := pullAction (k := 1) E.A (fun y => X (e y.1, f y.2)) (fun _ => by simp [totalDegree_X]) hD
    (fun y => rkill_X_sq _)
    (D' := D) (by omega) (by omega)
  nonzero := E.nonzero
  dim := E.dim
  coll := fun i i' a hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.coll _ _ _ (e.injective.ne hne) v hv
  func := fun i a a' hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.func _ _ _ (f.injective.ne hne) v hv
  total := fun i v hv => by
    rw [pullAction_ev]
    convert E.total (e i) v hv using 3
    simp only [map_sub, map_sum, bind₁_X_right, map_one]
    rw [Equiv.sum_comp f (fun a => (X (e i, a) : MvPolynomial (P × H) (ZMod p)))]
  onto := fun a v hv => by
    rw [pullAction_ev]
    convert E.onto (f a) v hv using 3
    simp only [map_sub, map_sum, bind₁_X_right, map_one]
    rw [Equiv.sum_comp e (fun i => (X (i, f a) : MvPolynomial (P × H) (ZMod p)))]

/-- **The hypothesis (Proposition D′).**  For every `q = p^a`, `a ≥ 1`, and `n ≥ N₀` with
`q⁵ ≤ n`, onto-FPHP^{n+q}_n has an onto evaluation through `Dq n q`. -/
def OntoEvalFamily (p : ℕ) [Fact p.Prime] (N₀ : ℕ) (Dq : ℕ → ℕ → ℕ) : Prop :=
  ∀ a n : ℕ, 1 ≤ a → N₀ ≤ n → (p ^ a) ^ 5 ≤ n →
    Nonempty (OEval p (Fin (n + p ^ a)) (Fin n) (Dq n (p ^ a)))

/-- The degree of EVERY-SURPLUS.md §4: `D_q = ⌊√(q/(5 ln n ln ln n))⌋`. -/
def DqPlus (n q : ℕ) : ℕ :=
  ⌊Real.sqrt ((q : ℝ) / (5 * Real.log n * Real.log (Real.log n)))⌋₊

/-- **B⁺'s parameter count.**  With `q ∣ B`, `u = B/q`, `n′ = ⌊N/u⌋`, `ρ = N − u n′`:
`u(n′+q) + ρ = N + B` and `u n′ + ρ = N`. -/
theorem bplus_count {N B q : ℕ} (hq : q ∣ B) :
    B / q * (N / (B / q) + q) + (N - B / q * (N / (B / q))) = N + B ∧
      B / q * (N / (B / q)) + (N - B / q * (N / (B / q))) = N := by
  have h1 : B / q * (N / (B / q)) ≤ N := Nat.mul_div_le N (B / q)
  have h2 : B / q * q = B := Nat.div_mul_cancel hq
  constructor
  · rw [Nat.mul_add, h2]; omega
  · omega

-- Legacy alternate theorem omitted from the endpoint-specific independent port.























-- Legacy alternate theorem omitted from the endpoint-specific independent port.
















-- Legacy alternate theorem omitted from the endpoint-specific independent port.























end TheoremP
