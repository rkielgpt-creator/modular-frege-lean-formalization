module

public import TheoremP.MobiusLiteral
public import TheoremP.D9Join

@[expose] public section

/-!
# Board steps of the bottom law for the unrestricted 6d−9 (port item 8)

`MixedTransfer.md`, "Returning to the original bottom literals".  `D` is the product, over the
free dense vertices `w ∈ H`, of the sums of their allowed incident edges `A w`.
* `EdgeMap.collide`, `EdgeMap.collide_prod` (collision): a forbidden edge at `w ∈ H` times `D`
  is zero **exactly**.
* `Board.allowed_absorb`, `Board.allowed_prod` (absorption): if `z` kills each forbidden edge,
  then `z · D ≡ z`, by the star equation of `Board` and telescoping over `H`.
These discharge the `D`-hypotheses of `D9.bottom_factor` (`D9Join.lean`).

Here `D` is the plain product, not its matching-normal form; the two agree on matchings, and
the collision is exact for the plain product.

Prior art checked: main at 985eaf9 (`Board.hit_mul` telescopes the full stars; `Literal.lower`
gives the forbidden-edge equations).  Written by the thread "Check the research companion
against the repo" (account 3), 22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p r : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {z : Poly p σ}

/-- The dense activation product. -/
def allowedProd (A : Vtx m n → Finset (E m n)) (H : Finset (Vtx m n)) : Poly p (E m n) :=
  ∏ w ∈ H, substar (A w)

lemma allowedProd_degree (A : Vtx m n → Finset (E m n)) (H : Finset (Vtx m n)) :
    (allowedProd (p := p) A H).totalDegree ≤ H.card := by
  simpa only [allowedProd, mul_one] using
    (deg_prod (s := H) (f := fun w => substar (p := p) (A w)) (fun _ _ => substar_degree _))

/-- **Collision**: a forbidden edge at `w` times the allowed star sum at `w` is zero. -/
theorem EdgeMap.collide (hx : EdgeMap S x) {w : Vtx m n} {A : Finset (E m n)}
    (hA : A ⊆ edgesAt w) {e : E m n} (he : e ∈ edgesAt w \ A) :
    S.ev (X (x e) * rename x (substar A)) = 0 := by
  obtain ⟨hw, hn⟩ := mem_sdiff.mp he
  have : X (x e) * rename x (substar (p := p) A) = rename x (X e * substar A) := by
    rw [map_mul, rename_X]
  rw [this]
  apply hx.identity (D := 2)
  · exact (totalDegree_mul _ _).trans (by
      have := substar_degree (p := p) A; have := totalDegree_X (R := ZMod p) e; omega)
  · intro M hm _
    rw [table, map_mul, eval_X, point]
    split
    · next hem => rw [one_mul, ← table, eval_substar_at hm hem (mem_filter.mp hw).2 hA, ite_eq_right hn]
    · rw [zero_mul]

theorem EdgeMap.collide_prod (hx : EdgeMap S x) {A : Vtx m n → Finset (E m n)}
    {H : Finset (Vtx m n)} {w : Vtx m n} (hwH : w ∈ H) (hA : A w ⊆ edgesAt w) {e : E m n}
    (he : e ∈ edgesAt w \ A w) : S.ev (X (x e) * rename x (allowedProd (p := p) A H)) = 0 := by
  rw [allowedProd, ← mul_prod_erase H _ hwH, map_mul (rename x), ← mul_assoc, map_mul S.ev,
    hx.collide hA he, zero_mul]

/-- **Absorption at one vertex**: if `z` kills every forbidden edge at `w`, the allowed star
sum at `w` acts as one on `z`. -/
theorem Board.allowed_absorb (B : Board S x) (hv : v ∈ S.A 0) (hz : z.totalDegree ≤ r)
    {w : Vtx m n} {A : Finset (E m n)} (hA : A ⊆ edgesAt w)
    (hf : ∀ e ∈ edgesAt w \ A, ZeroAt S v (r+1) (z * X (x e))) :
    ZeroAt S v (r+1) (z * rename x (substar A) - z) := by
  have h1 := B.star_mul hv hz w
  have h2 : ZeroAt S v (r+1) (z * rename x (substar (p := p) (edgesAt w \ A))) := by
    rw [substar, map_sum, mul_sum]
    exact ZeroAt.sum fun e he => by rw [rename_X]; exact hf e he
  have eq : rename x (starPoly (p := p) w) = rename x (substar (edgesAt w \ A)) +
      rename x (substar A) := by
    rw [← map_add, substar_sdiff hA]
  rw [eq] at h1
  convert h1.sub h2 using 1
  ring

/-- **Absorption for the dense product** (telescoping over `H`). -/
theorem Board.allowed_prod (B : Board S x) (hv : v ∈ S.A 0) (hz : z.totalDegree ≤ r)
    {A : Vtx m n → Finset (E m n)} (H : Finset (Vtx m n)) (hA : ∀ w ∈ H, A w ⊆ edgesAt w)
    (hf : ∀ w ∈ H, ∀ e ∈ edgesAt w \ A w, ZeroAt S v (r+1) (z * X (x e))) :
    ZeroAt S v (r + H.card + 1) (z * rename x (allowedProd (p := p) A H) - z) := by
  induction H using Finset.induction_on with
  | empty => simp [allowedProd, ZeroAt]
  | @insert w H hw ih =>
    have ih' := ih (fun u hu => hA u (mem_insert_of_mem hu))
      (fun u hu => hf u (mem_insert_of_mem hu))
    have a1 := ih'.right (y := rename x (substar (p := p) (A w)))
      ((totalDegree_rename_le _ _).trans (substar_degree _)) (le_refl _)
    have a2 := (B.allowed_absorb hv hz (hA w (mem_insert_self w H))
      (hf w (mem_insert_self w H))).up (show r + 1 ≤ r + H.card + 1 + 1 by omega)
    rw [allowedProd, prod_insert hw, card_insert_of_notMem hw, map_mul]
    rw [show r + (H.card + 1) + 1 = r + H.card + 1 + 1 by omega]
    convert a1.add a2 using 1
    rw [allowedProd]
    ring

/-- A multiplier that kills every edge of a literal's set kills the literal (via
`Literal.correction`). -/
theorem Literal.kill {u y : Poly p σ} {T : Finset (E m n)} {dy c : ℕ}
    (hl : Literal S x u T) (B : Board S x) (hv : v ∈ S.A 0) (hd : y.totalDegree ≤ dy)
    (he : ∀ e ∈ T, ZeroAt S v c (y * X (x e))) (fit : 1 + dy ≤ c) :
    ZeroAt S v c (y * u) := by
  have h1 := (hl.correction B hv).left hd fit
  have h2 : ZeroAt S v c (y * rename x (substar (p := p) T)) := by
    rw [substar, map_sum, mul_sum]
    exact ZeroAt.sum fun e he' => by rw [rename_X]; exact he e he'
  convert h1.add h2 using 1
  ring

lemma zeroAt_of_ev {f : Poly p σ} {c : ℕ} (h : S.ev f = 0) : ZeroAt S v c f := by
  simp [ZeroAt, h]

/-- **Bottom law for a mixed live singleton** (port item 8 on the board).  The gate is
`1 − Y` with `Y ≡_a D ℓ`, `D` the dense activation product over `H` with allowed sets `A`.
Each literal edge is either a forbidden dense edge (killed exactly by collision) or a diffuse
edge killed by `ℓ` at level `c`; every forbidden dense edge occurs in some literal.  The
diffuse absorption `lℓ` (the partition of the diffuse tree) stays a hypothesis. -/
theorem Board.bottom_mixed {ι : Type} {I : Finset ι} {u : ι → Poly p σ}
    {T : ι → Finset (E m n)} {A : Vtx m n → Finset (E m n)} {H : Finset (Vtx m n)}
    {Y ℓ : Poly p σ} {a c μ hℓ Δ : ℕ} (B : Board S x) (hv : v ∈ S.A 0)
    (hl : ∀ i ∈ I, Literal S x (u i) (T i)) (hA : ∀ w ∈ H, A w ⊆ edgesAt w)
    (hY : ZeroAt S v a (Y - rename x (allowedProd A H) * ℓ)) (dY : Y.totalDegree ≤ μ)
    (edges : ∀ i ∈ I, ∀ e ∈ T i, (∃ w ∈ H, e ∈ edgesAt w \ A w) ∨ ZeroAt S v c (ℓ * X (x e)))
    (cover : ∀ w ∈ H, ∀ e ∈ edgesAt w \ A w, ∃ i ∈ I, e ∈ T i)
    (lℓ : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt S v r (z*u j)) →
      ZeroAt S v (r+hℓ) (z*ℓ - z))
    (f1 : 1 + μ ≤ 2*Δ) (f2 : a + 1 ≤ 2*Δ) (f3 : c + H.card ≤ 2*Δ)
    (f4 : H.card + 1 ≤ Δ) (f5 : H.card + hℓ ≤ Δ) (f6 : a ≤ Δ) :
    LocalGate.JoinLaw S Δ I u (1 - Y) v := by
  set D := rename x (allowedProd (p := p) A H)
  have dD : D.totalDegree ≤ H.card :=
    (totalDegree_rename_le x _).trans (allowedProd_degree (p := p) A H)
  constructor
  · intro j hj
    have e1 := (hl j hj).correction B hv |>.left dY f1
    have e2 := hY.right (y := rename x (substar (p := p) (T j)))
      ((totalDegree_rename_le _ _).trans (substar_degree _)) f2
    have e3 : ZeroAt S v (2*Δ) (D * ℓ * rename x (substar (p := p) (T j))) := by
      rw [substar, map_sum, mul_sum]
      refine ZeroAt.sum fun e he => ?_
      rw [rename_X]
      rcases edges j hj e he with ⟨w, hw, hew⟩ | hd
      · apply zeroAt_of_ev
        have := EdgeMap.collide_prod B.edge hw (hA w hw) hew
        rw [show D * ℓ * X (x e) = X (x e) * D * ℓ by ring, map_mul, this, zero_mul]
      · have := hd.left dD (show c + H.card ≤ 2*Δ from f3)
        convert this using 1; ring
    convert (e1.add e2).add e3 using 1
    ring
  · intro r z hz h
    have hf : ∀ w ∈ H, ∀ e ∈ edgesAt w \ A w, ZeroAt S v (r+1) (z * X (x e)) := by
      intro w hw e he
      obtain ⟨i, hi, hei⟩ := cover w hw e he
      exact (hl i hi).lower B.edge hei (h i hi)
    have e1 := (B.allowed_prod hv hz H hA hf).up (show r + H.card + 1 ≤ r + Δ by omega)
    have hzD : (z*D).totalDegree ≤ r + H.card := (totalDegree_mul _ _).trans (by omega)
    have hk : ∀ j ∈ I, ZeroAt S v (r+H.card) (z*D*u j) := by
      intro j hj
      have := (h j hj).left dD (show r + H.card ≤ r + H.card from le_rfl)
      convert this using 1; ring
    have e2 := (lℓ (r+H.card) (z*D) hzD hk).up (show r + H.card + hℓ ≤ r + Δ by omega)
    have e3 := hY.left hz (show a + r ≤ r + Δ by omega)
    convert (ZeroAt.cube (by simp) : ZeroAt S v (r+Δ) (0 : Poly p σ)).sub
      ((e1.add e2).add e3) using 1
    ring

end TheoremP.Mobius