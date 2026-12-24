module

public import TheoremP.LocalJoin

@[expose] public section

/-!
# Algebraic steps of the unrestricted 6d−9 port (items 4, 8, 9; item 7 at every prime)

Port list: `audits/unrestricted-6d9-audit-2.md` §3; source `MixedTransfer.md`.  All statements
are conditional: board-level facts (tree identity, collisions, absorption) are hypotheses.
* `pow_idem`: `g^{p−1} ≡ g` for **every** prime, including `p = 2` (main's `booleanise`
  in `GradedBooleanise` assumes `3 ≤ p`).
* `idem_of_partition` (item 4): a leaf partition with success × failure ≡ 0 gives `f² ≡ f`.
* `union_sel`, `union_up` and their `Y = g^{p−1}` forms, `prefix_join` (item 9): union law →
  `selectors` hypotheses → `JoinLaw` on the odd side.
* `bottom_factor` (item 8): `Y ≡ D ℓ`, collision and absorption → `JoinLaw` for `1 − Y`.

Prior art checked: main at 985eaf9 (`LocalJoin.selectors`, `fuse`, `GradedBooleanise`,
`GradedUnionLaw.g_union`, `MobiusBottom.Board.bottom_join`); no statement here is on main.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Graded.D9
open RankApprox ModFrege MvPolynomial Graded
variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {v : V}

lemma pow_idem_aux (g : Poly p σ) {s e : ℕ} (hg : g.totalDegree ≤ e)
    (h : ZeroAt E v s (g*g - g)) : ∀ k : ℕ, ZeroAt E v (s + k*e) (g^(k+1) - g)
  | 0 => by simpa using ZeroAt.cube (E := E) (v := v) (i := s) (x := g - g) (by simp)
  | k+1 => by
    have ih := pow_idem_aux g hg h k
    have h1 : ZeroAt E v (s + (k+1)*e) ((g^(k+1) - g) * g) := ih.right hg (by nlinarith)
    have h2 : ZeroAt E v (s + (k+1)*e) (g*g - g) := h.up (by omega)
    have := h1.add h2
    convert this using 1
    ring

/-- **Booleanisation**: `g² ≡_s g` and `deg g ≤ e` give `g^{p−1} ≡_{s+(p−2)e} g`. -/
theorem pow_idem (g : Poly p σ) {s e j : ℕ} (hg : g.totalDegree ≤ e)
    (h : ZeroAt E v s (g*g - g)) (fit : s + (p-2)*e ≤ j) :
    ZeroAt E v j (g^(p-1) - g) := by
  have hp := (Fact.out : p.Prime).two_le
  have := (pow_idem_aux g hg h (p-2)).up fit
  rwa [show p-2+1 = p-1 by omega] at this

/-- **Odd-side join from prefixes** (port item 9, selector step).  `Y k` is the gate polynomial
of the first `k` children (`Y 0 = 0`).  If the full prefix bounds every child and each prefix
difference is killed by the complement of its new child, `Y m` satisfies the join law, through
main's `selectors` with the telescoping differences. -/
theorem prefix_join {B : ℕ → Poly p σ} (Y : ℕ → Poly p σ) {m μ : ℕ} (h0 : Y 0 = 0)
    (deg : ∀ i ∈ Finset.range m, (Y (i+1) - Y i).totalDegree ≤ μ)
    (up : ∀ i ∈ Finset.range m, ZeroAt E v (4*μ) ((1 - Y m) * B i))
    (sel : ∀ i ∈ Finset.range m, ZeroAt E v (4*μ) ((Y (i+1) - Y i) * (1 - B i))) :
    LocalGate.JoinLaw E (4*μ) (Finset.range m) B (Y m) v :=
  LocalGate.selectors (fun i => Y (i+1) - Y i)
    (by rw [Finset.sum_range_sub, h0, sub_zero]) deg up sel

section Union
variable {gF gG gU YF YG YU : Poly p σ} {s e eY : ℕ}

lemma deg_one_sub {f : Poly p σ} {e : ℕ} (h : f.totalDegree ≤ e) : (1 - f).totalDegree ≤ e :=
  (totalDegree_sub _ _).trans (max_le (by simp) h)

lemma deg_sub' {f g : Poly p σ} {e : ℕ} (hf : f.totalDegree ≤ e) (hg : g.totalDegree ≤ e) :
    (f - g).totalDegree ≤ e :=
  (totalDegree_sub _ _).trans (max_le hf hg)

/-- **Selector equation from the union law** (the `g` level). -/
lemma union_sel (dF : gF.totalDegree ≤ e) (dG : gG.totalDegree ≤ e)
    (hU : ZeroAt E v s (gU - (gF + gG - gF*gG))) (hG : ZeroAt E v s (gG*gG - gG)) :
    ZeroAt E v (s+e) ((gU - gF) * (1 - gG)) := by
  have h1 := hU.right (deg_one_sub dG) le_rfl
  have h2 := hG.left (deg_one_sub dF) (show s + e ≤ s + e from le_rfl)
  have := h1.sub h2
  convert this using 1
  ring

/-- **Upper equation from the union law** (`F ∪ {i} = F`). -/
lemma union_up (dF : gF.totalDegree ≤ e)
    (hU : ZeroAt E v s (gF - (gF + gG - gF*gG))) : ZeroAt E v s ((1 - gF) * gG) := by
  convert (ZeroAt.cube (by simp) : ZeroAt E v s (0 : Poly p σ)).sub hU using 1
  ring

/-- The selector equation for the Booleanised polynomials `Y = g^{p−1}`. -/
lemma union_sel_Y (dF : gF.totalDegree ≤ e) (dG : gG.totalDegree ≤ e) (dU : gU.totalDegree ≤ e)
    (dYG : YG.totalDegree ≤ eY) (he : e ≤ eY)
    (hU : ZeroAt E v s (gU - (gF + gG - gF*gG))) (hG : ZeroAt E v s (gG*gG - gG))
    (yU : ZeroAt E v s (YU - gU)) (yF : ZeroAt E v s (YF - gF)) (yG : ZeroAt E v s (YG - gG)) :
    ZeroAt E v (s+eY) ((YU - YF) * (1 - YG)) := by
  have a1 := yU.right (deg_one_sub dYG) le_rfl
  have a2 := yF.right (deg_one_sub dYG) le_rfl
  have a3 := (union_sel dF dG hU hG).up (show s + e ≤ s + eY by omega)
  have a4 := yG.left (deg_sub' (dU.trans he) (dF.trans he)) (show s + eY ≤ s + eY from le_rfl)
  have := ((a1.sub a2).add a3).sub a4
  convert this using 1
  ring

/-- The upper equation for the Booleanised polynomials. -/
lemma union_up_Y (dF : gF.totalDegree ≤ e) (dYG : YG.totalDegree ≤ eY)
    (he : e ≤ eY) (hU : ZeroAt E v s (gF - (gF + gG - gF*gG)))
    (yF : ZeroAt E v s (YF - gF)) (yG : ZeroAt E v s (YG - gG)) :
    ZeroAt E v (s+eY) ((1 - YF) * YG) := by
  have a1 := (union_up dF hU).up (show s ≤ s + eY by omega)
  have a2 := yF.right dYG le_rfl
  have a3 := yG.left (deg_one_sub (dF.trans he)) (show s + eY ≤ s + eY from le_rfl)
  have := (a1.sub a2).add a3
  convert this using 1
  ring

end Union

/-- **Bottom law from the factorisation** (port item 8, algebraic step).  The bottom OR gets
`1 − Y` with `Y ≡_a D·ℓ` (`D` the dense activation product, `ℓ` the diffuse success sum).
`up` is the collision step (`D ℓ` kills each literal), `lD` and `lℓ` are the two absorption
steps (a multiplier killing every literal is fixed by `D` and by `ℓ`).  Then `1 − Y` satisfies
the join law at any budget `Δ` covering the costs. -/
theorem bottom_factor {ι : Type} {I : Finset ι} {u : ι → Poly p σ} {Y D ℓ : Poly p σ}
    {a c kD hD hℓ dY du Δ : ℕ} (hY : ZeroAt E v a (Y - D*ℓ))
    (dD : D.totalDegree ≤ kD) (du' : ∀ j ∈ I, (u j).totalDegree ≤ du)
    (up : ∀ j ∈ I, ZeroAt E v c (D*ℓ*u j))
    (lD : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt E v r (z*u j)) →
      ZeroAt E v (r+hD) (z*D - z))
    (lℓ : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt E v r (z*u j)) →
      ZeroAt E v (r+hℓ) (z*ℓ - z))
    (f1 : a + du ≤ 2*Δ) (f2 : c ≤ 2*Δ) (f3 : hD ≤ Δ) (f4 : kD + hℓ ≤ Δ) (f5 : a ≤ Δ) :
    LocalGate.JoinLaw E Δ I u (1 - Y) v := by
  constructor
  · intro j hj
    have h1 := (hY.right (du' j hj) (le_refl _)).up f1
    have h2 := (up j hj).up f2
    convert h1.add h2 using 1
    ring
  · intro r z hz h
    have e1 := (lD r z hz h).up (show r + hD ≤ r + Δ by omega)
    have hzD : (z*D).totalDegree ≤ r + kD := (totalDegree_mul _ _).trans (by omega)
    have hk : ∀ j ∈ I, ZeroAt E v (r+kD) (z*D*u j) := by
      intro j hj
      have := (h j hj).left dD (show r + kD ≤ r + kD from le_rfl)
      convert this using 1; ring
    have e2 := (lℓ (r+kD) (z*D) hzD hk).up (show r + kD + hℓ ≤ r + Δ by omega)
    have e3 := hY.left hz (show a + r ≤ r + Δ by omega)
    convert (ZeroAt.cube (by simp) : ZeroAt E v (r+Δ) (0 : Poly p σ)).sub
      ((e1.add e2).add e3) using 1
    ring

/-- **Idempotence from the leaf partition** (port item 4, algebraic step).  If the success
leaves `s a` and failure leaves `t b` of a tree partition one (`Σ s + Σ t ≡_c 1`) and every
success kills every failure, the success sum is idempotent. -/
theorem idem_of_partition {α β : Type} {A : Finset α} {B : Finset β} (s : α → Poly p σ)
    (t : β → Poly p σ) {c d j : ℕ} (dS : (∑ a ∈ A, s a).totalDegree ≤ d)
    (part : ZeroAt E v c ((∑ a ∈ A, s a) + (∑ b ∈ B, t b) - 1))
    (kill : ∀ a ∈ A, ∀ b ∈ B, ZeroAt E v j (s a * t b)) (fit : c + d ≤ j) :
    ZeroAt E v j ((∑ a ∈ A, s a) * (∑ a ∈ A, s a) - ∑ a ∈ A, s a) := by
  have h1 := part.left dS fit
  have h2 : ZeroAt E v j ((∑ a ∈ A, s a) * (∑ b ∈ B, t b)) := by
    rw [Finset.sum_mul]
    exact ZeroAt.sum fun a ha => by rw [Finset.mul_sum]; exact ZeroAt.sum fun b hb => kill a ha b hb
  convert h1.sub h2 using 1
  ring

end TheoremP.Graded.D9
