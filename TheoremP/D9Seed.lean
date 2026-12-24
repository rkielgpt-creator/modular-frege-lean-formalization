module

public import TheoremP.MobiusStars

@[expose] public section

/-!
# Seeded query trees under an outside factor (port item 3, seed layer)

`DeferredActivation.md` §Tree: every path value is multiplied by the outside factor `X_E`.
Besides edge tests and star blocks, the tree may
* **force** an edge present (omit the absent branch): legitimate when the outside factor times
  the path times `1 − X_e` vanishes exactly (`X_E X_e = X_E` for a latent or committed `E` edge);
* record an edge **absent** (omit the present branch): legitimate when the outside factor times
  the path times `X_e` vanishes exactly (an edge conflicting with `E`);
* end in a **dead** leaf (value zero): legitimate when the outside factor times the path
  vanishes exactly (a discarded star answer incompatible with `E`).
`Valid z₀ acc t` records these side conditions along every path.

* `seed_identity`: for a valid tree, any `z` with `deg (z₀ z acc) ≤ r`:
  `z₀ z · Σ_leaves path ≡ z₀ z · acc` at level `r + height`.
* `seed_identity_mod`: the same with each leaf path replaced by `q'(P)` (e.g. its truncation),
  given the per-leaf tail equations.

Prior art checked: main at 985eaf9 and `D9Tree.lean` (unseeded trees, PR 734); nothing with
forced or omitted branches.  Written by the thread "Check the research companion against the
repo" (account 3), 22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p r : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n}

inductive STree (m n : ℕ) (α : Type) : Type
  | leaf : α → STree m n α
  | dead : STree m n α
  | test : E m n → STree m n α → STree m n α → STree m n α
  | star : Vtx m n → (E m n → STree m n α) → STree m n α
  | force : E m n → STree m n α → STree m n α
  | absent : E m n → STree m n α → STree m n α

namespace STree
variable {α : Type}

def height : STree m n α → ℕ
  | leaf _ => 0
  | dead => 0
  | test _ t0 t1 => max (height t0) (height t1) + 1
  | star w c => (edgesAt w).sup (fun e => height (c e)) + 1
  | force _ t => height t + 1
  | absent _ t => height t + 1

/-- Leaf sum of `F label path`, the path accumulated from `acc`. -/
def lsum (F : α → Poly p (E m n) → Poly p (E m n)) :
    Poly p (E m n) → STree m n α → Poly p (E m n)
  | acc, leaf a => F a acc
  | _, dead => 0
  | acc, test e t0 t1 => lsum F ((1 - X e) * acc) t0 + lsum F (X e * acc) t1
  | acc, star w c => ∑ e ∈ edgesAt w, lsum F (X e * acc) (c e)
  | acc, force e t => lsum F (X e * acc) t
  | acc, absent e t => lsum F ((1 - X e) * acc) t

def AllLeaves (Q : α → Poly p (E m n) → Prop) : Poly p (E m n) → STree m n α → Prop
  | acc, leaf a => Q a acc
  | _, dead => True
  | acc, test e t0 t1 => AllLeaves Q ((1 - X e) * acc) t0 ∧ AllLeaves Q (X e * acc) t1
  | acc, star w c => ∀ e ∈ edgesAt w, AllLeaves Q (X e * acc) (c e)
  | acc, force e t => AllLeaves Q (X e * acc) t
  | acc, absent e t => AllLeaves Q ((1 - X e) * acc) t

/-- The exact side conditions of forced, absent and dead nodes under the outside factor. -/
def Valid (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (z₀ : Poly p σ) :
    Poly p (E m n) → STree m n α → Prop
  | _, leaf _ => True
  | acc, dead => S.ev (z₀ * rename x acc) = 0
  | acc, test e t0 t1 => Valid S x z₀ ((1 - X e) * acc) t0 ∧ Valid S x z₀ (X e * acc) t1
  | acc, star w c => ∀ e ∈ edgesAt w, Valid S x z₀ (X e * acc) (c e)
  | acc, force e t => S.ev (z₀ * rename x ((1 - X e) * acc)) = 0 ∧ Valid S x z₀ (X e * acc) t
  | acc, absent e t => S.ev (z₀ * rename x (X e * acc)) = 0 ∧
      Valid S x z₀ ((1 - X e) * acc) t

private lemma zeroAt_ev {f : Poly p σ} {c : ℕ} (h : S.ev f = 0) : ZeroAt S v c f := by
  simp [ZeroAt, h]

private lemma ev_factor {z₀ z : Poly p σ} {Q : Poly p σ} (h : S.ev (z₀ * Q) = 0) :
    S.ev (z₀ * z * Q) = 0 := by
  rw [show z₀ * z * Q = z * (z₀ * Q) by ring, map_mul, h, mul_zero]

lemma deg_mul_one {f g : Poly p σ} {r : ℕ} (hf : f.totalDegree ≤ r) (hg : g.totalDegree ≤ 1) :
    (f * g).totalDegree ≤ r + 1 := (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)

/-- **Seeded tree identity.** -/
theorem seed_identity (B : Board S x) (hv : v ∈ S.A 0) (z₀ : Poly p σ) (t : STree m n α) :
    ∀ {acc : Poly p (E m n)} {r : ℕ} {z : Poly p σ}, Valid S x z₀ acc t →
      (z₀ * z * rename x acc).totalDegree ≤ r →
      ZeroAt S v (r + height t) (z₀ * z * rename x (lsum (fun _ P => P) acc t) -
        z₀ * z * rename x acc) := by
  have dX : ∀ e, (X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e => (totalDegree_X _).le
  have dN : ∀ e, (1 - X (R := ZMod p) (x e)).totalDegree ≤ 1 := fun e =>
    (totalDegree_sub _ _).trans (max_le (by simp) (dX e))
  have key : ∀ (z : Poly p σ) (f acc : Poly p (E m n)),
      z₀ * z * rename x (f * acc) = z₀ * z * rename x acc * rename x f := by
    intro z f acc; rw [map_mul]; ring
  have hgt : ∀ (a b : ℕ), a ≤ b → ∀ {r : ℕ}, r + 1 + a ≤ r + (b + 1) := by intros; omega
  induction t with
  | leaf a => intro acc r z _ _; simp [lsum, ZeroAt]
  | dead =>
    intro acc r z hV _
    apply zeroAt_ev
    rw [lsum, map_zero, mul_zero, zero_sub, map_neg, ev_factor hV]; simp
  | test e t0 t1 ih0 ih1 =>
    intro acc r z hV hd
    have h0 := (ih0 (z := z) (r := r+1) hV.1 (by
      rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one hd (dN e))).up
      (hgt _ _ (le_max_left (height t0) (height t1)))
    have h1 := (ih1 (z := z) (r := r+1) hV.2 (by
      rw [key]; simpa [rename_X] using deg_mul_one hd (dX e))).up
      (hgt _ _ (le_max_right (height t0) (height t1)))
    simp only [height, lsum, map_add, mul_add]
    convert h0.add h1 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | star w c ih =>
    intro acc r z hV hd
    have hs := (B.star_mul hv hd w).up (show r + 1 ≤ r + height (star w c) by
      simp only [height]; omega)
    have hc : ZeroAt S v (r + height (star w c)) (∑ e ∈ edgesAt w,
        (z₀ * z * rename x (lsum (fun _ P => P) (X e * acc) (c e)) -
          z₀ * z * rename x (X e * acc))) :=
      ZeroAt.sum fun e he => by
        have := ih e (z := z) (r := r+1) (hV e he) (by rw [key, rename_X]; exact deg_mul_one hd (dX e))
        refine this.up ?_
        have : height (c e) ≤ (edgesAt w).sup (fun e => height (c e)) :=
          le_sup (f := fun e => height (c e)) he
        simp only [height]; omega
    rw [starPoly, substar, map_sum] at hs
    simp only [lsum, map_sum, mul_sum]
    convert hc.add hs using 1
    simp only [key, rename_X, sum_sub_distrib, mul_sub, mul_one, mul_sum]
    ring
  | force e t ih =>
    intro acc r z hV hd
    have h1 := (ih (z := z) (r := r+1) hV.2 (by rw [key]; simpa [rename_X] using deg_mul_one hd (dX e))).up
      (hgt _ _ le_rfl)
    have h2 : ZeroAt S v (r + height (force e t)) (z₀ * z * rename x ((1 - X e) * acc)) :=
      zeroAt_ev (ev_factor hV.1)
    simp only [height] at h2 ⊢
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring
  | absent e t ih =>
    intro acc r z hV hd
    have h1 := (ih (z := z) (r := r+1) hV.2 (by
      rw [key]; simpa [map_sub, map_one, rename_X] using deg_mul_one hd (dN e))).up
      (hgt _ _ le_rfl)
    have h2 : ZeroAt S v (r + height (absent e t)) (z₀ * z * rename x (X e * acc)) :=
      zeroAt_ev (ev_factor hV.1)
    simp only [height] at h2 ⊢
    simp only [lsum]
    convert h1.sub h2 using 1
    rw [key, key]
    simp only [map_sub, map_one, rename_X]
    ring

lemma lsum_sub (F G : α → Poly p (E m n) → Poly p (E m n)) (t : STree m n α) :
    ∀ acc, lsum (fun a P => F a P - G a P) acc t = lsum F acc t - lsum G acc t := by
  induction t with
  | leaf a => intro acc; rfl
  | dead => intro acc; simp [lsum]
  | test e t0 t1 ih0 ih1 => intro acc; simp only [lsum, ih0, ih1]; ring
  | star w c ih => intro acc; simp only [lsum, ih, sum_sub_distrib]
  | force e t ih => intro acc; simp only [lsum, ih]
  | absent e t ih => intro acc; simp only [lsum, ih]

lemma lsum_zeroAt {z : Poly p σ} {j : ℕ} (F : α → Poly p (E m n) → Poly p (E m n))
    (t : STree m n α) : ∀ acc, AllLeaves (fun a P => ZeroAt S v j (z * rename x (F a P))) acc t →
      ZeroAt S v j (z * rename x (lsum F acc t)) := by
  induction t with
  | leaf a => intro acc h; exact h
  | dead => intro acc _; simp [lsum, ZeroAt]
  | test e t0 t1 ih0 ih1 =>
    intro acc h
    simp only [lsum, map_add, mul_add]
    exact (ih0 _ h.1).add (ih1 _ h.2)
  | star w c ih =>
    intro acc h
    simp only [lsum, map_sum, mul_sum]
    exact ZeroAt.sum fun e he => ih e _ (h e he)
  | force e t ih => intro acc h; exact ih _ h
  | absent e t ih => intro acc h; exact ih _ h

/-- **Seeded tree identity with modified leaves** (e.g. truncated leaf values `X_E [P]_{<k}`),
given the per-leaf tail equations. -/
theorem seed_identity_mod (B : Board S x) (hv : v ∈ S.A 0) (z₀ : Poly p σ) (t : STree m n α)
    {r j : ℕ} {z : Poly p σ} (hV : Valid S x z₀ 1 t) (hz : (z₀ * z).totalDegree ≤ r)
    (fit : r + height t ≤ j) (q' : α → Poly p (E m n) → Poly p (E m n))
    (tail : AllLeaves (fun a P => ZeroAt S v j (z₀ * z * rename x (P - q' a P))) 1 t) :
    ZeroAt S v j (z₀ * z * rename x (lsum q' 1 t) - z₀ * z) := by
  have h := (seed_identity B hv z₀ t (z := z) hV (by simpa using hz)).up fit
  have hs := lsum_zeroAt (S := S) (x := x) (v := v) (fun a P => P - q' a P) t 1 tail
  rw [lsum_sub] at hs
  simp only [map_one, mul_one] at h
  convert h.sub hs using 1
  rw [map_sub, mul_sub]
  ring

/-- Side condition of a **forced** edge of `E` under the outside factor `X_E`. -/
lemma force_valid (hx : EdgeMap S x) {Eset : Finset (E m n)} {e : E m n} (he : e ∈ Eset)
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

/-- Side condition of an edge recorded **absent** because it conflicts with `E`. -/
lemma absent_valid (hx : EdgeMap S x) {Eset : Finset (E m n)} {e f : E m n} (hf : f ∈ Eset)
    {w : Vtx m n} (hew : At w e) (hfw : At w f) (hne : e ≠ f) (acc : Poly p (E m n)) :
    S.ev (rename x (mon Eset) * rename x (X e * acc)) = 0 := by
  have h0 : S.ev (rename x (mon (K := ZMod p) Eset * X e)) = 0 := by
    apply hx.identity (D := Eset.card + 1)
    · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_X _).le)
      exact (totalDegree_finsetProd _ _).trans
          ((sum_le_sum fun i _ => (totalDegree_X (R := ZMod p) i).le).trans (by simp))
    · intro M hm _
      rw [table, map_mul, eval_mon, eval_X, point]
      by_cases h : Eset ⊆ M
      · have : e ∉ M := fun heM => not_matching_of_at heM (h hf) hew hfw hne hm
        rw [if_neg this, mul_zero]
      · rw [ite_eq_right h, zero_mul]
  rw [map_mul (rename x) (X e), ← mul_assoc, ← map_mul (rename x), map_mul S.ev, h0,
    zero_mul]

end STree
end TheoremP.Mobius
