module

public import TheoremP.MobiusStars

@[expose] public section

/-!
# Node-wise truncated query trees: the tree identity with no charge for tree height
# (port item 3, replaces the height-charged forms)

Referee read, PR 746 §3 finding 1: the real stage trees (MixedSwitching §Tree) have height
`≥ cn`, far above any usable level, so `D9Tree.tree_identity` and `D9Seed.seed_identity`
(which charge `height`) apply only inside one block.  The hand proof (AdaptiveStars "From
weighted supports"; MixedSwitching §Quotient interface) truncates at block ends.

`TTree` has the node kinds of `STree` plus `cut`, which replaces the accumulated value `acc`
by `q acc` (e.g. `[acc]_{<k}`).  `bh` is the **block height** (up to the next cut).

* `trunc_identity`: at a fixed level `j`, with `deg (z₀ z) ≤ r₀`, `deg q(·) ≤ k`,
  `r₀ + k + bh ≤ j` at every cut, and at every cut the overshoot tail equation
  `z₀ z (q acc − acc) ≡_j 0`:  `z₀ z · Σ_leaves ≡_j z₀ z · acc`.  No `height` anywhere.
* `trunc_force_valid`, `trunc_absent_valid`: the seed side conditions under `X_E`.

Prior art checked: main at the merge base (`D9Tree`, `D9Seed`, both height-charged).
Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n}

inductive TTree (m n : ℕ) (α : Type) : Type
  | leaf : α → TTree m n α
  | dead : TTree m n α
  | test : E m n → TTree m n α → TTree m n α → TTree m n α
  | star : Vtx m n → (E m n → TTree m n α) → TTree m n α
  | force : E m n → TTree m n α → TTree m n α
  | absent : E m n → TTree m n α → TTree m n α
  | cut : TTree m n α → TTree m n α

namespace TTree
variable {α : Type} (q : Poly p (E m n) → Poly p (E m n))

/-- Block height: the height up to the next cut. -/
def bh : TTree m n α → ℕ
  | leaf _ => 0
  | dead => 0
  | test _ t0 t1 => max (bh t0) (bh t1) + 1
  | star w c => (edgesAt w).sup (fun e => bh (c e)) + 1
  | force _ t => bh t + 1
  | absent _ t => bh t + 1
  | cut _ => 0

/-- Leaf sum of the accumulated (node-wise truncated) values. -/
def lsum : Poly p (E m n) → TTree m n α → Poly p (E m n)
  | acc, leaf _ => acc
  | _, dead => 0
  | acc, test e t0 t1 => lsum ((1 - X e) * acc) t0 + lsum (X e * acc) t1
  | acc, star w c => ∑ e ∈ edgesAt w, lsum (X e * acc) (c e)
  | acc, force e t => lsum (X e * acc) t
  | acc, absent e t => lsum ((1 - X e) * acc) t
  | acc, cut t => lsum (q acc) t

/-- A property at every cut, of the incoming value and the subtree below the cut. -/
def AtCuts (Q : Poly p (E m n) → TTree m n α → Prop) : Poly p (E m n) → TTree m n α → Prop
  | _, leaf _ => True
  | _, dead => True
  | acc, test e t0 t1 => AtCuts Q ((1 - X e) * acc) t0 ∧ AtCuts Q (X e * acc) t1
  | acc, star w c => ∀ e ∈ edgesAt w, AtCuts Q (X e * acc) (c e)
  | acc, force e t => AtCuts Q (X e * acc) t
  | acc, absent e t => AtCuts Q ((1 - X e) * acc) t
  | acc, cut t => Q acc t ∧ AtCuts Q (q acc) t

/-- Exact side conditions of forced, absent and dead nodes under the outside factor. -/
def Valid (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (z₀ : Poly p σ) :
    Poly p (E m n) → TTree m n α → Prop
  | _, leaf _ => True
  | acc, dead => S.ev (z₀ * rename x acc) = 0
  | acc, test e t0 t1 => Valid S x z₀ ((1 - X e) * acc) t0 ∧ Valid S x z₀ (X e * acc) t1
  | acc, star w c => ∀ e ∈ edgesAt w, Valid S x z₀ (X e * acc) (c e)
  | acc, force e t => S.ev (z₀ * rename x ((1 - X e) * acc)) = 0 ∧ Valid S x z₀ (X e * acc) t
  | acc, absent e t => S.ev (z₀ * rename x (X e * acc)) = 0 ∧
      Valid S x z₀ ((1 - X e) * acc) t
  | acc, cut t => Valid S x z₀ (q acc) t

private lemma zeroAt_ev' {f : Poly p σ} {c : ℕ} (h : S.ev f = 0) : ZeroAt S v c f := by
  simp [ZeroAt, h]

private lemma ev_factor' {z₀ z : Poly p σ} {Q : Poly p σ} (h : S.ev (z₀ * Q) = 0) :
    S.ev (z₀ * z * Q) = 0 := by
  rw [show z₀ * z * Q = z * (z₀ * Q) by ring, map_mul, h, mul_zero]

private lemma deg_mul_one' {f g : Poly p σ} {r : ℕ} (hf : f.totalDegree ≤ r)
    (hg : g.totalDegree ≤ 1) : (f * g).totalDegree ≤ r + 1 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)

/-- **Truncated tree identity, no charge for tree height.** -/
theorem trunc_identity (B : Board S x) (hv : v ∈ S.A 0) (z₀ z : Poly p σ) {r₀ k j : ℕ}
    (hz : (z₀ * z).totalDegree ≤ r₀)
    (hq : ∀ P, (rename x (q P)).totalDegree ≤ k) (t : TTree m n α) :
    ∀ {acc : Poly p (E m n)} {r : ℕ}, Valid q S x z₀ acc t →
      (z₀ * z * rename x acc).totalDegree ≤ r → r + bh t ≤ j →
      AtCuts q (fun acc t' => r₀ + k + bh t' ≤ j ∧
        ZeroAt S v j (z₀ * z * rename x (q acc - acc))) acc t →
      ZeroAt S v j (z₀ * z * rename x (lsum q acc t) - z₀ * z * rename x acc) := by
  have dX : ∀ e, (X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e => (totalDegree_X _).le
  have dN : ∀ e, (1 - X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e =>
    (totalDegree_sub _ _).trans (max_le (by simp) (dX e))
  have key : ∀ (f acc : Poly p (E m n)),
      z₀ * z * rename x (f * acc) = z₀ * z * rename x acc * rename x f := by
    intro f acc; rw [map_mul]; ring
  induction t with
  | leaf a => intro acc r _ _ _ _; simp [lsum, ZeroAt]
  | dead =>
    intro acc r hV _ _ _
    apply zeroAt_ev'
    rw [lsum, map_zero, mul_zero, zero_sub, map_neg, ev_factor' hV]; simp
  | test e t0 t1 ih0 ih1 =>
    intro acc r hV hd hj hc
    have h0 := ih0 (r := r+1) hV.1
      (by rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one' hd (dN e))
      (by simp only [bh] at hj; omega) hc.1
    have h1 := ih1 (r := r+1) hV.2
      (by rw [key]; simpa [rename_X] using deg_mul_one' hd (dX e))
      (by simp only [bh] at hj; omega) hc.2
    simp only [lsum, map_add, mul_add]
    convert h0.add h1 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | star w c ih =>
    intro acc r hV hd hj hc
    have hs := (B.star_mul hv hd w).up (show r + 1 ≤ j by simp only [bh] at hj; omega)
    have hch : ZeroAt S v j (∑ e ∈ edgesAt w,
        (z₀ * z * rename x (lsum q (X e * acc) (c e)) - z₀ * z * rename x (X e * acc))) :=
      ZeroAt.sum fun e he => by
        have hle : bh (c e) ≤ (edgesAt w).sup (fun e => bh (c e)) :=
          le_sup (f := fun e => bh (c e)) he
        exact ih e (r := r+1) (hV e he)
          (by rw [key, rename_X]; exact deg_mul_one' hd (dX e))
          (by simp only [bh] at hj; omega) (hc e he)
    rw [starPoly, substar, map_sum] at hs
    simp only [lsum, map_sum, mul_sum]
    convert hch.add hs using 1
    simp only [key, rename_X, sum_sub_distrib, mul_sub, mul_one, mul_sum]
    ring
  | force e t ih =>
    intro acc r hV hd hj hc
    have h1 := ih (r := r+1) hV.2
      (by rw [key]; simpa [rename_X] using deg_mul_one' hd (dX e))
      (by simp only [bh] at hj; omega) hc
    have h2 : ZeroAt S v j (z₀ * z * rename x ((1 - X e) * acc)) :=
      zeroAt_ev' (ev_factor' hV.1)
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | absent e t ih =>
    intro acc r hV hd hj hc
    have h1 := ih (r := r+1) hV.2
      (by rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one' hd (dN e))
      (by simp only [bh] at hj; omega) hc
    have h2 : ZeroAt S v j (z₀ * z * rename x (X e * acc)) :=
      zeroAt_ev' (ev_factor' hV.1)
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | cut t ih =>
    intro acc r hV _ _ hc
    have h1 := ih (r := r₀ + k) hV
      ((totalDegree_mul _ _).trans (Nat.add_le_add hz (hq acc))) hc.1.1 hc.2
    have h2 := hc.1.2
    simp only [lsum]
    convert h1.add h2 using 1
    rw [map_sub]
    ring

/-- Side conditions at a level: the forced, absent and dead nodes need only vanish at
level `j` after the multiplier (a discarded answer meeting `B` is zero below `k` exactly and
its higher terms are tail supports, MixedSwitching §Quotient interface). -/
def ValidAt (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (v : Alg (ZMod p) m n)
    (y : Poly p σ) (j : ℕ) : Poly p (E m n) → TTree m n α → Prop
  | _, leaf _ => True
  | acc, dead => ZeroAt S v j (y * rename x acc)
  | acc, test e t0 t1 => ValidAt S x v y j ((1 - X e) * acc) t0 ∧
      ValidAt S x v y j (X e * acc) t1
  | acc, star w c => ∀ e ∈ edgesAt w, ValidAt S x v y j (X e * acc) (c e)
  | acc, force e t => ZeroAt S v j (y * rename x ((1 - X e) * acc)) ∧
      ValidAt S x v y j (X e * acc) t
  | acc, absent e t => ZeroAt S v j (y * rename x (X e * acc)) ∧
      ValidAt S x v y j ((1 - X e) * acc) t
  | acc, cut t => ValidAt S x v y j (q acc) t

/-- **Truncated tree identity with side conditions at the level** (`ValidAt`). -/
theorem trunc_identity_at (B : Board S x) (hv : v ∈ S.A 0) (z₀ z : Poly p σ) {r₀ k j : ℕ}
    (hz : (z₀ * z).totalDegree ≤ r₀)
    (hq : ∀ P, (rename x (q P)).totalDegree ≤ k) (t : TTree m n α) :
    ∀ {acc : Poly p (E m n)} {r : ℕ}, ValidAt q S x v (z₀ * z) j acc t →
      (z₀ * z * rename x acc).totalDegree ≤ r → r + bh t ≤ j →
      AtCuts q (fun acc t' => r₀ + k + bh t' ≤ j ∧
        ZeroAt S v j (z₀ * z * rename x (q acc - acc))) acc t →
      ZeroAt S v j (z₀ * z * rename x (lsum q acc t) - z₀ * z * rename x acc) := by
  have dX : ∀ e, (X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e => (totalDegree_X _).le
  have dN : ∀ e, (1 - X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e =>
    (totalDegree_sub _ _).trans (max_le (by simp) (dX e))
  have key : ∀ (f acc : Poly p (E m n)),
      z₀ * z * rename x (f * acc) = z₀ * z * rename x acc * rename x f := by
    intro f acc; rw [map_mul]; ring
  induction t with
  | leaf a => intro acc r _ _ _ _; simp [lsum, ZeroAt]
  | dead =>
    intro acc r hV _ _ _
    have h0 := (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub hV
    simp only [lsum, map_zero, mul_zero]
    exact h0
  | test e t0 t1 ih0 ih1 =>
    intro acc r hV hd hj hc
    have h0 := ih0 (r := r+1) hV.1
      (by rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one' hd (dN e))
      (by simp only [bh] at hj; omega) hc.1
    have h1 := ih1 (r := r+1) hV.2
      (by rw [key]; simpa [rename_X] using deg_mul_one' hd (dX e))
      (by simp only [bh] at hj; omega) hc.2
    simp only [lsum, map_add, mul_add]
    convert h0.add h1 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | star w c ih =>
    intro acc r hV hd hj hc
    have hs := (B.star_mul hv hd w).up (show r + 1 ≤ j by simp only [bh] at hj; omega)
    have hch : ZeroAt S v j (∑ e ∈ edgesAt w,
        (z₀ * z * rename x (lsum q (X e * acc) (c e)) - z₀ * z * rename x (X e * acc))) :=
      ZeroAt.sum fun e he => by
        have hle : bh (c e) ≤ (edgesAt w).sup (fun e => bh (c e)) :=
          le_sup (f := fun e => bh (c e)) he
        exact ih e (r := r+1) (hV e he)
          (by rw [key, rename_X]; exact deg_mul_one' hd (dX e))
          (by simp only [bh] at hj; omega) (hc e he)
    rw [starPoly, substar, map_sum] at hs
    simp only [lsum, map_sum, mul_sum]
    convert hch.add hs using 1
    simp only [key, rename_X, sum_sub_distrib, mul_sub, mul_one, mul_sum]
    ring
  | force e t ih =>
    intro acc r hV hd hj hc
    have h1 := ih (r := r+1) hV.2
      (by rw [key]; simpa [rename_X] using deg_mul_one' hd (dX e))
      (by simp only [bh] at hj; omega) hc
    have h2 : ZeroAt S v j (z₀ * z * rename x ((1 - X e) * acc)) :=
      hV.1
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | absent e t ih =>
    intro acc r hV hd hj hc
    have h1 := ih (r := r+1) hV.2
      (by rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one' hd (dN e))
      (by simp only [bh] at hj; omega) hc
    have h2 : ZeroAt S v j (z₀ * z * rename x (X e * acc)) :=
      hV.1
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | cut t ih =>
    intro acc r hV _ _ hc
    have h1 := ih (r := r₀ + k) hV
      ((totalDegree_mul _ _).trans (Nat.add_le_add hz (hq acc))) hc.1.1 hc.2
    have h2 := hc.1.2
    simp only [lsum]
    convert h1.add h2 using 1
    rw [map_sub]
    ring

/-- Exact side conditions imply the level ones. -/
lemma Valid.toAt {z₀ z : Poly p σ} {j : ℕ} (t : TTree m n α) :
    ∀ {acc : Poly p (E m n)}, Valid q S x z₀ acc t → ValidAt q S x v (z₀ * z) j acc t := by
  induction t with
  | leaf a => intro acc _; trivial
  | dead => intro acc h; exact zeroAt_ev' (ev_factor' h)
  | test e t0 t1 ih0 ih1 => intro acc h; exact ⟨ih0 h.1, ih1 h.2⟩
  | star w c ih => intro acc h e he; exact ih e (h e he)
  | force e t ih => intro acc h; exact ⟨zeroAt_ev' (ev_factor' h.1), ih h.2⟩
  | absent e t ih => intro acc h; exact ⟨zeroAt_ev' (ev_factor' h.1), ih h.2⟩
  | cut t ih => intro acc h; exact ih h

/-- **Degree at the cuts (H3).**  If the cut has degree `≤ k`, every block below a cut has
height `≤ H`, and the root satisfies `deg acc + bh ≤ k + H`, then every value entering a cut
has degree `≤ k + H`. -/
theorem cut_degree {k H : ℕ} (hq : ∀ P, (q P).totalDegree ≤ k) (t : TTree m n α) :
    ∀ {acc : Poly p (E m n)}, acc.totalDegree + bh t ≤ k + H →
      AtCuts q (fun _ t' => bh t' ≤ H) acc t →
      AtCuts q (fun acc _ => acc.totalDegree ≤ k + H) acc t := by
  have dX : ∀ (e : E m n) (a : Poly p (E m n)), (X e * a).totalDegree ≤ a.totalDegree + 1 :=
    fun e a => (totalDegree_mul _ _).trans (by
      have := (totalDegree_X (R := ZMod p) e).le; omega)
  have dN : ∀ (e : E m n) (a : Poly p (E m n)),
      ((1 - X e) * a).totalDegree ≤ a.totalDegree + 1 :=
    fun e a => (totalDegree_mul _ _).trans (by
      have : (1 - X (R := ZMod p) e).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X _).le)
      omega)
  induction t with
  | leaf a => intros; trivial
  | dead => intros; trivial
  | test e t0 t1 ih0 ih1 =>
    intro acc hd hb
    simp only [bh] at hd
    exact ⟨ih0 (by have := dN e acc; omega) hb.1, ih1 (by have := dX e acc; omega) hb.2⟩
  | star w c ih =>
    intro acc hd hb e he
    simp only [bh] at hd
    have hle : bh (c e) ≤ (edgesAt w).sup (fun e => bh (c e)) :=
      le_sup (f := fun e => bh (c e)) he
    exact ih e (by have := dX e acc; omega) (hb e he)
  | force e t ih =>
    intro acc hd hb; simp only [bh] at hd; exact ih (by have := dX e acc; omega) hb
  | absent e t ih =>
    intro acc hd hb; simp only [bh] at hd; exact ih (by have := dN e acc; omega) hb
  | cut t ih =>
    intro acc hd hb
    simp only [bh] at hd
    exact ⟨by omega, ih (by have := hq acc; have := hb.1; omega) hb.2⟩

/-- Side condition of a forced edge of `E` under `X_E`. -/
lemma trunc_force_valid (hx : EdgeMap S x) {Eset : Finset (E m n)} {e : E m n} (he : e ∈ Eset)
    (acc : Poly p (E m n)) :
    S.ev (rename x (mon Eset) * rename x ((1 - X e) * acc)) = 0 := by
  have h0 : S.ev (rename x (mon (K := ZMod p) Eset * (1 - X e))) = 0 := by
    apply hx.identity (D := Eset.card + 1)
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
      · exact (totalDegree_finsetProd _ _).trans
          ((sum_le_sum fun i _ => (totalDegree_X (R := ZMod p) i).le).trans (by simp))
      · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X _).le)
    · intro M _ _
      rw [table, map_mul, eval_mon, map_sub, map_one, eval_X, point]
      by_cases h : Eset ⊆ M
      · rw [ite_eq_left h, if_pos (h he)]; ring
      · rw [ite_eq_right h, zero_mul]
  rw [map_mul (rename x) (1 - X e), ← mul_assoc, ← map_mul (rename x), map_mul S.ev, h0,
    zero_mul]

/-! ### Truncation by degree and the bridge from support tails -/

/-- Truncation below `k`: keep the monomials of degree `< k`. -/
def truncK (k : ℕ) (P : Poly p (E m n)) : Poly p (E m n) :=
  ∑ d ∈ P.support.filter (fun d => d.degree < k), monomial d (P.coeff d)

/-- Supports of the overshoot monomials (degree `≥ k`). -/
def overSupp (k : ℕ) (P : Poly p (E m n)) : Finset (Finset (E m n)) :=
  (P.support.filter (fun d => ¬ d.degree < k)).image (fun d => d.support)

lemma truncK_degree (k : ℕ) (P : Poly p (E m n)) : (truncK k P).totalDegree ≤ k := by
  unfold truncK
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have := (Finset.mem_filter.mp hd).2
  have h2 : d.degree = d.sum (fun _ e => e) := rfl
  rw [h2] at this
  exact this.le

lemma sub_truncK (k : ℕ) (P : Poly p (E m n)) :
    P - truncK k P = ∑ d ∈ P.support.filter (fun d => ¬ d.degree < k),
      monomial d (P.coeff d) := by
  have h := P.as_sum
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun d => d.degree < k)] at h
  unfold truncK
  nth_rewrite 1 [h]
  ring

lemma monomial_split (d : E m n →₀ ℕ) (c : ZMod p) :
    ∃ g : Poly p (E m n), g.totalDegree ≤ d.degree ∧ monomial d c = g * mon d.support := by
  refine ⟨C c * ∏ i ∈ d.support, X i ^ (d i - 1), ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    have h2 : d.degree = ∑ i ∈ d.support, d i := rfl
    rw [h2]
    exact Finset.sum_le_sum fun i _ =>
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_X (R := ZMod p) i).le)).trans (by omega)
  · rw [monomial_eq, Finsupp.prod, mon, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    rw [← pow_succ]
    congr 1
    omega

/-- **Bridge from support tails** (for item 2's decoder): if `X_T ≡ 0` at level `2|T|` for
every overshoot support `T` of `acc` (the shape of `Tails`), then the per-cut overshoot tail
equation of `trunc_identity` holds, at level `j ≥ 3D + r₀` for `deg acc ≤ D`. -/
theorem cut_tail (z₀ z : Poly p σ) {k D r₀ j : ℕ} {acc : Poly p (E m n)}
    (hT : ∀ T ∈ overSupp k acc, ZeroAt S v (2*T.card) (rename x (mon T)))
    (hacc : acc.totalDegree ≤ D) (hz : (z₀ * z).totalDegree ≤ r₀) (fit : 3*D + r₀ ≤ j) :
    ZeroAt S v j (z₀ * z * rename x (truncK k acc - acc)) := by
  have e : z₀ * z * rename x (truncK k acc - acc) =
      0 - z₀ * z * rename x (acc - truncK k acc) := by rw [map_sub, map_sub]; ring
  rw [e]
  refine (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub ?_
  rw [sub_truncK, map_sum, mul_sum]
  refine ZeroAt.sum fun d hd => ?_
  obtain ⟨g, hg, hgd⟩ := monomial_split (p := p) d (acc.coeff d)
  have hdD : d.degree ≤ D := (le_totalDegree (Finset.mem_filter.mp hd).1).trans hacc
  have hcard : d.support.card ≤ d.degree := by
    have h2 : d.degree = ∑ i ∈ d.support, d i := rfl
    rw [h2, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hT' := hT d.support (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
  have := hT'.left (y := z₀ * z * rename x g)
    ((totalDegree_mul _ _).trans (Nat.add_le_add hz ((totalDegree_rename_le _ _).trans hg)))
    (show 2 * d.support.card + (r₀ + d.degree) ≤ j by omega)
  rw [hgd, map_mul]
  convert this using 1
  ring

/-- All overshoot supports at the cuts of a tree truncated by `truncK k`: the support family
that item 2's count must cover. -/
def cutSupports (k : ℕ) : Poly p (E m n) → TTree m n α → Finset (Finset (E m n))
  | _, leaf _ => ∅
  | _, dead => ∅
  | acc, test e t0 t1 => cutSupports k ((1 - X e) * acc) t0 ∪ cutSupports k (X e * acc) t1
  | acc, star w c => (edgesAt w).biUnion fun e => cutSupports k (X e * acc) (c e)
  | acc, force e t => cutSupports k (X e * acc) t
  | acc, absent e t => cutSupports k ((1 - X e) * acc) t
  | acc, cut t => overSupp k acc ∪ cutSupports k (truncK k acc) t

/-- **Tails on the support family give every per-cut tail equation.** -/
theorem cuts_of_tails (z₀ z : Poly p σ) {k D r₀ j : ℕ} (hz : (z₀ * z).totalDegree ≤ r₀)
    (fit : 3*D + r₀ ≤ j) (t : TTree m n α) : ∀ {acc : Poly p (E m n)},
    AtCuts (truncK k) (fun acc t' => acc.totalDegree ≤ D ∧ r₀ + k + bh t' ≤ j) acc t →
    (∀ T ∈ cutSupports k acc t, ZeroAt S v (2*T.card) (rename x (mon T))) →
    AtCuts (truncK k) (fun acc t' => r₀ + k + bh t' ≤ j ∧
      ZeroAt S v j (z₀ * z * rename x (truncK k acc - acc))) acc t := by
  induction t with
  | leaf a => intros; trivial
  | dead => intros; trivial
  | test e t0 t1 ih0 ih1 =>
    intro acc h hT
    exact ⟨ih0 h.1 fun T hT' => hT T (Finset.mem_union_left _ hT'),
      ih1 h.2 fun T hT' => hT T (Finset.mem_union_right _ hT')⟩
  | star w c ih =>
    intro acc h hT e he
    exact ih e (h e he) fun T hT' => hT T (Finset.mem_biUnion.mpr ⟨e, he, hT'⟩)
  | force e t ih => intro acc h hT; exact ih h hT
  | absent e t ih => intro acc h hT; exact ih h hT
  | cut t ih =>
    intro acc h hT
    exact ⟨⟨h.1.2, cut_tail z₀ z (fun T hT' => hT T (Finset.mem_union_left _ hT')) h.1.1 hz fit⟩,
      ih h.2 fun T hT' => hT T (Finset.mem_union_right _ hT')⟩

/-! ### The matching truncation (the cut of the hand proof) -/

/-- The cut of MixedSwitching: matching-normal form truncated below `k`, i.e. main's
`trunc k (table P)`.  Conflicting products vanish and repeated edges collapse. -/
def mcut (k : ℕ) (P : Poly p (E m n)) : Poly p (E m n) := trunc k (table P)

lemma mcut_degree (k : ℕ) (P : Poly p (E m n)) :
    (rename x (mcut (p := p) k P)).totalDegree ≤ k :=
  (totalDegree_rename_le _ _).trans ((trunc_degree _ k).trans (Nat.sub_le _ _))

/-- **Per-cut tail equation from main's `Tails`.**  If the matching coefficients of `acc`
of size `≥ k` satisfy `Tails` (`X_T ≡ 0` at level `2|T|`), then
`z (mcut k acc − acc) ≡ 0` at level `2D + r₀`. -/
theorem mcut_tail (hx : EdgeMap S x) {z : Poly p σ} {k D r₀ j : ℕ} {acc : Poly p (E m n)}
    (ht : Tails S x v k D (table acc)) (hacc : acc.totalDegree ≤ D)
    (hz : z.totalDegree ≤ r₀) (fit : 2*D + r₀ ≤ j) :
    ZeroAt S v j (z * rename x (mcut k acc - acc)) := by
  set So := ∑ T : Finset (E m n) with ¬ (IsMatching T ∧ T.card < k),
    C (wt (table acc) T) * mon T
  have hpoly : mcut k acc - rebuild (table acc) = 0 - So := by
    rw [mcut, trunc, rebuild, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset (E m n) => IsMatching T ∧ T.card < k)]
    ring
  have key : S.ev (z * rename x (mcut k acc - acc)) = S.ev (z * rename x (0 - So)) := by
    rw [← hpoly, map_mul, map_mul, map_sub, map_sub, map_sub, map_sub, ev_rebuild S x acc]
  have hS : ZeroAt S v j (z * rename x So) := by
    rw [map_sum, mul_sum]
    refine ZeroAt.sum fun T hT => ?_
    have hT' := (Finset.mem_filter.mp hT).2
    by_cases hm : IsMatching T
    · have hk : k ≤ T.card := by by_contra h; exact hT' ⟨hm, by omega⟩
      by_cases hw : wt (table acc) T = 0
      · simp [hw, ZeroAt]
      have hD : T.card ≤ D := by
        by_contra h; exact hw (wt_degree (by omega))
      have h1 := (ht T hm hk hD hw).left (y := z * C (wt (table acc) T))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega))
        (show 2 * T.card + r₀ ≤ j by omega)
      rw [map_mul, rename_C]
      convert h1 using 1
      ring
    · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]
  have h0 : ZeroAt S v j (z * rename x (0 - So)) := by
    rw [map_sub, map_zero, mul_sub, mul_zero]
    exact (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub hS
  unfold ZeroAt at h0 ⊢
  rwa [key]

end TTree
end TheoremP.Mobius
