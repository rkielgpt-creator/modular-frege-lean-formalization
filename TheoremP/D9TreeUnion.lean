module

public import TheoremP.D9Leaves

@[expose] public section

/-!
# The tree union identity (port item 6, tree part; MixedTransfer l. 37–42)

Prior art checked (22 Dec, 21:30 UTC): `GradedUnionLaw.c_union_level` / `union_low` /
`g_union` take the per-`(E, U)` tree union identity as hypothesis `hu`; `D9Join.union_sel` /
`union_up` and `D9Assembly.odd_side` take the law for the gate polynomials.  The third Lean seat
confirmed (21:29 UTC) it has not started the union step; no file on main or on the port
branches states it.  The referee's addendum (`audits/d9-leaf-target.md`, 21:25 UTC) fixes the
objects: each family has its own tree, `f_{F,U}` is its existence-of-success leaf sum, and
prefixes are related only by this law.

For three trees (on `F ∪ G`, `F`, `G`) with success sums `s, sF, sG` and failure sums
`n, nF, nG`, all under an outside factor `z` (`= X_E`), at level `a`:
* partitions `z(1 − s − n) ≡ 0` (and for `F`, `G`): the truncation identity (`root_tot`) with
  the cutoff / discarded / exhausted leaves vanishing;
* cross kills: a success leaf of `F` (or `G`) has a certificate `ℓ` (its winner's diffuse
  factor: `z(1 − ℓ)·acc ≡ 0`) which every failure leaf of the `F ∪ G` tree kills
  (`z ℓ·acc' ≡ 0`, the winner being active for `F ∪ G` too); a success leaf of the `F ∪ G` tree
  has a certificate killed by every failure leaf of `F` or by every failure leaf of `G`;
* every leaf value has degree `≤ D` (after `mcut`, `D = k`).
Then **`z·(s − (sF + sG − sF·sG)) ≡ 0` at level `a + 2D`** (`tree_union`).  This is `hu` of
`GradedUnionLaw` for one `(E, U)`.  The proof multiplies whole leaf sums (`wlsum_zeroAt`
twice); no leaf of one tree is matched to a leaf of another.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset

variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {v : V}

lemma deg_mul_le {x y : Poly p σ} {a b : ℕ} (hx : x.totalDegree ≤ a) (hy : y.totalDegree ≤ b) :
    (x * y).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hx hy)

lemma deg_add_le' {x y : Poly p σ} {a : ℕ} (hx : x.totalDegree ≤ a) (hy : y.totalDegree ≤ a) :
    (x + y).totalDegree ≤ a :=
  (totalDegree_add _ _).trans (max_le hx hy)

lemma deg_one_sub_le {x : Poly p σ} {a : ℕ} (hx : x.totalDegree ≤ a) :
    (1 - x).totalDegree ≤ a :=
  (totalDegree_sub _ _).trans (max_le (by simp) hx)

/-- **The union law from partitions and cross kills** (pure algebra). -/
theorem union_alg {z s n sF nF sG nG : Poly p σ} {a D : ℕ}
    (ds : s.totalDegree ≤ D) (dn : n.totalDegree ≤ D) (dsF : sF.totalDegree ≤ D)
    (dnF : nF.totalDegree ≤ D) (dsG : sG.totalDegree ≤ D) (dnG : nG.totalDegree ≤ D)
    (pU : ZeroAt E v a (z * (1 - s - n))) (pF : ZeroAt E v a (z * (1 - sF - nF)))
    (pG : ZeroAt E v a (z * (1 - sG - nG)))
    (cF : ZeroAt E v (a + D) (z * sF * n)) (cG : ZeroAt E v (a + D) (z * sG * n))
    (cU : ZeroAt E v (a + 2 * D) (z * s * nF * nG)) :
    ZeroAt E v (a + 2 * D) (z * (s - (sF + sG - sF * sG))) := by
  have e1 : ZeroAt E v (a + 2 * D) (z * (n - n * nF * nG)) := by
    have t1 := pF.left (y := n) dn (show a + D ≤ a + 2 * D by omega)
    have t2 := pG.left (y := n * (nF + sF)) (deg_mul_le dn (deg_add_le' dnF dsF))
      (show a + (D + D) ≤ a + 2 * D by omega)
    have t3 := cG.right (y := nF) dnF (show a + D + D ≤ a + 2 * D by omega)
    have t4 := cF.right (y := nG + sG) (deg_add_le' dnG dsG) (show a + D + D ≤ a + 2 * D by omega)
    convert ((t1.add t2).add t3).add t4 using 1
    ring
  have e2 : ZeroAt E v (a + 2 * D) (z * (nF * nG - n * nF * nG)) := by
    have t1 := pU.left (y := nF * nG) (deg_mul_le dnF dnG) (show a + (D + D) ≤ a + 2 * D by omega)
    convert t1.add cU using 1
    ring
  have e3 : ZeroAt E v (a + 2 * D) (z * ((1 - sF) * (1 - sG) - nF * nG)) := by
    have t1 := pF.left (y := 1 - sG) (deg_one_sub_le dsG) (show a + D ≤ a + 2 * D by omega)
    have t2 := pG.left (y := nF) dnF (show a + D ≤ a + 2 * D by omega)
    convert t1.add t2 using 1
    ring
  have e0 := pU.up (show a ≤ a + 2 * D by omega)
  convert ((e3.add e2).sub e1).sub e0 using 1
  ring

end TheoremP.Graded

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Graded

variable {m n p : ℕ} [Fact p.Prime] {α : Type}
  (q : Poly p (E m n) → Poly p (E m n))
  {σ V : Type} [AddCommGroup V] [Module (ZMod p) V] {S : System p σ V} {v : V}
  (x : E m n → σ)

lemma AtLeaves.and {Q₁ Q₂ : α → Poly p (E m n) → Prop} (t : TTree m n α) :
    ∀ {acc}, AtLeaves q Q₁ acc t → AtLeaves q Q₂ acc t →
      AtLeaves q (fun a P => Q₁ a P ∧ Q₂ a P) acc t := by
  induction t with
  | leaf a => intro acc h1 h2; exact ⟨h1, h2⟩
  | dead => intro acc _ _; trivial
  | test e t0 t1 ih0 ih1 => intro acc h1 h2; exact ⟨ih0 h1.1 h2.1, ih1 h1.2 h2.2⟩
  | star w c ih => intro acc h1 h2 e he; exact ih e (h1 e he) (h2 e he)
  | force e t ih => intro acc h1 h2; exact ih h1 h2
  | absent e t ih => intro acc h1 h2; exact ih h1 h2
  | cut t ih => intro acc h1 h2; exact ih h1 h2

/-- A weighted leaf sum has degree at most the leaves' bound. -/
lemma wlsum_degree {D : ℕ} (w : α → ZMod p) (t : TTree m n α) :
    ∀ {acc}, AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) acc t →
      (rename x (wlsum q w acc t)).totalDegree ≤ D := by
  induction t with
  | leaf a =>
    intro acc h
    have h' : (rename x acc).totalDegree ≤ D := h
    simp only [wlsum, map_mul, algHom_C]
    exact (totalDegree_mul _ _).trans (by
      rw [algebraMap_eq, totalDegree_C]; simpa using h')
  | dead => intro acc _; simp [wlsum]
  | test e t0 t1 ih0 ih1 =>
    intro acc h; simp only [wlsum, map_add]; exact deg_add_le' (ih0 h.1) (ih1 h.2)
  | star w c ih =>
    intro acc h; simp only [wlsum, map_sum]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ih e (h e he))
  | force e t ih => intro acc h; exact ih h
  | absent e t ih => intro acc h; exact ih h
  | cut t ih => intro acc h; exact ih h

/-- Failure leaves of `tY` that kill a certificate `ℓ` kill every leaf value `P` with
`z(1 − ℓ)P ≡ 0`, against the whole failure sum. -/
lemma leaf_kill {z ℓ : Poly p σ} {P : Poly p (E m n)} {a D : ℕ} (fw : α → ZMod p)
    (tY : TTree m n α) (h1 : ZeroAt S v a (z * (1 - ℓ) * rename x P))
    (dP : (rename x P).totalDegree ≤ D)
    (hY : AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tY)
    (dY : AtLeaves q (fun _ P' => (rename x P').totalDegree ≤ D) 1 tY) :
    ZeroAt S v (a + D) (z * rename x P * rename x (wlsum q fw 1 tY)) := by
  refine wlsum_zeroAt q x fw tY 1 (AtLeaves.mono q (fun b P' h => ?_) _ _ (AtLeaves.and q tY hY dY))
  rcases h.1 with h0 | hb
  · exact Or.inl h0
  · right
    have t1 := h1.right h.2 le_rfl
    have t2 := hb.right dP le_rfl
    convert t1.add t2 using 1
    ring

/-- **Cross kill**: success sum of `tX` times failure sum of `tY`. -/
theorem cross_kill {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (tX tY : TTree m n α)
    (hX : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tY) 1 tX)
    (dX : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tX)
    (dY : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tY) :
    ZeroAt S v (a + D) (z * rename x (wlsum q sw 1 tX) * rename x (wlsum q fw 1 tY)) := by
  have h := wlsum_zeroAt (S := S) (v := v) (f := z * rename x (wlsum q fw 1 tY)) (j := a + D) q x sw tX 1
    (AtLeaves.mono q (fun l P h => ?_) _ _ (AtLeaves.and q tX hX dX))
  · convert h using 1; ring
  rcases h.1 with h0 | ⟨ℓ, h1, hY⟩
  · exact Or.inl h0
  · right
    convert leaf_kill q x fw tY h1 h.2 hY dY using 1
    ring

/-- **Triple kill**: success sum of the union tree times both failure sums. -/
theorem triple_kill {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (tU tF tG : TTree m n α)
    (hU : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      (AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tF ∨
       AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tG)) 1 tU)
    (dU : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tU)
    (dF : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tF)
    (dG : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tG) :
    ZeroAt S v (a + 2 * D) (z * rename x (wlsum q sw 1 tU) * rename x (wlsum q fw 1 tF) *
      rename x (wlsum q fw 1 tG)) := by
  have h := wlsum_zeroAt (S := S) (v := v) (f := z * (rename x (wlsum q fw 1 tF) * rename x (wlsum q fw 1 tG)))
    (j := a + 2 * D) q x sw tU 1 (AtLeaves.mono q (fun l P h => ?_) _ _ (AtLeaves.and q tU hU dU))
  · convert h using 1; ring
  rcases h.1 with h0 | ⟨ℓ, h1, hF | hG⟩
  · exact Or.inl h0
  · right
    have k := (leaf_kill q x fw tF h1 h.2 hF dF).right (wlsum_degree q x fw tG dG)
      (show a + D + D ≤ a + 2 * D by omega)
    convert k using 1; ring
  · right
    have k := (leaf_kill q x fw tG h1 h.2 hG dG).right (wlsum_degree q x fw tF dF)
      (show a + D + D ≤ a + 2 * D by omega)
    convert k using 1; ring

/-- **The tree union identity** for one `(E, U)` (MixedTransfer l. 37–42): from the three
partitions and the cross kills, `z·(f_{F∪G} − (f_F + f_G − f_F f_G)) ≡ 0` at level `a + 2D`. -/
theorem tree_union {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (tU tF tG : TTree m n α)
    (dU : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tU)
    (dF : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tF)
    (dG : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tG)
    (pU : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tU) - rename x (wlsum q fw 1 tU))))
    (pF : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tF) - rename x (wlsum q fw 1 tF))))
    (pG : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tG) - rename x (wlsum q fw 1 tG))))
    (sF : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tU) 1 tF)
    (sG : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tU) 1 tG)
    (sU : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      (AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tF ∨
       AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 tG)) 1 tU) :
    ZeroAt S v (a + 2 * D) (z * (rename x (wlsum q sw 1 tU) -
      (rename x (wlsum q sw 1 tF) + rename x (wlsum q sw 1 tG) -
        rename x (wlsum q sw 1 tF) * rename x (wlsum q sw 1 tG)))) :=
  union_alg (wlsum_degree q x sw tU dU) (wlsum_degree q x fw tU dU)
    (wlsum_degree q x sw tF dF) (wlsum_degree q x fw tF dF)
    (wlsum_degree q x sw tG dG) (wlsum_degree q x fw tG dG) pU pF pG
    (cross_kill q x sw fw tF tU sF dF dU) (cross_kill q x sw fw tG tU sG dG dU)
    (triple_kill q x sw fw tU tF tG sU dU dF dG)

/-- The existence-of-success weight on stage-tree labels (any success index): the output
`f_{F,U}` of the tree on family `F` is `wlsum (mcut k) anySuccess 1 (root E U k F …)`;
the failure sum uses `isFailure`. -/
def anySuccess (a : Stage.Label m n) : ZMod p :=
  match a.1 with
  | .success _ => 1
  | _ => 0

end TheoremP.Mobius.Leaves
