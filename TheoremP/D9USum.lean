module

public import TheoremP.D9Bottom
public import TheoremP.MobiusTrunc
public import TheoremP.GradedSignedSum

@[expose] public section

/-!
# The U-sum returns the dense factor `D_J` (port items 5–6, inversion step)

`MixedTransfer.md` l. 81–87, as written out by the referee in `audits/d9-leaf-target.md` §3.
`D = allowedProd A H` is the dense activation product of a term.

* `enS A H U`: the activation scalar `en_U(J)` ("`U` covers every vertex of `H` by an allowed
  edge"); it is the second Lean seat's `enU U J` with `J.A`, `J.H` unfolded.
* `table_allowedProd`: on a matching `U`, `D(U) = en_U`.
* `wt_allowedProd`: for a matching `E`, the matching coefficient of `D` at `E` is the signed
  sum `d(E) = Σ_{U ⊆ E} (−1)^{|E|−|U|} en_U`.
* `usum_en`: the signed sum over `U ⊆ E` of `en_U · ℓ` is `d(E) · ℓ` (the scalar coefficient
  of `X_E ℓ` in `c_{J}(E)`).
* `c_dense_level`: if the fixed-`U` outputs satisfy `f U ≡ X_U · en_U · ℓ` at level `a` for
  every `U ⊆ E` (MixedTransfer l. 83), then `c(E) ≡ d(E) · X_E · ℓ` at level `a + |E|`.
* `dense_sum_level`: summing over the matchings `|E| < k` gives `Y ≡ D · ℓ` at level
  `a + k`, the shape of `hY` in `Board.bottom_mixed`.
* `trunc_allowedProd`, `trunc_allowedProd_ev`: `Σ_{|E|<k} d(E) X_E` (which is
  `trunc k (table D)`) agrees with `D` on every matching, hence exactly under the edge map,
  when `|H| < k`.

No characteristic assumption beyond the ambient `ZMod p`; the sign is that of `Switch.coeff`.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {A : Vtx m n → Finset (E m n)} {H : Finset (Vtx m n)}

/-- The activation scalar `en_U`: `U` covers every vertex of `H` by an allowed edge. -/
def enS (p : ℕ) (A : Vtx m n → Finset (E m n)) (H : Finset (Vtx m n)) (U : Finset (E m n)) :
    ZMod p :=
  if ∀ w ∈ H, ∃ e ∈ U, At w e ∧ e ∈ A w then 1 else 0

/-- **On a matching, the dense product is the activation scalar.** -/
theorem table_allowedProd {U : Finset (E m n)} (hU : IsMatching U)
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) :
    table (allowedProd (p := p) A H) U = enS p A H U := by
  rw [table, allowedProd, map_prod]
  unfold enS
  split
  · next h =>
    refine prod_eq_one fun w hw => ?_
    obtain ⟨e, he, hwe, hin⟩ := h w hw
    exact (eval_substar_at hU he hwe (hA w hw)).trans (by simp only [hin, ↓reduceIte])
  · next h =>
    push Not at h
    obtain ⟨w, hw, hno⟩ := h
    refine prod_eq_zero hw ?_
    rw [substar, map_sum]
    refine sum_eq_zero fun i hi => ?_
    have hiU : i ∉ U := fun hiU => hno i hiU (mem_filter.mp (hA w hw hi)).2 hi
    simp [point, hiU]

/-- **Inversion on the subsets of `E`**: the matching coefficient of `D` at a matching `E`
is the signed sum of the activation scalars. -/
theorem wt_allowedProd {E' : Finset (E m n)} (hE : IsMatching E')
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) :
    wt (table (allowedProd (p := p) A H)) E' =
      ∑ U ∈ E'.powerset, (-1 : ZMod p) ^ (E'.card - U.card) * enS p A H U := by
  unfold wt Switch.coeff
  refine sum_congr rfl fun U hU => ?_
  rw [empty_union, table_allowedProd (IsMatching.mono (mem_powerset.mp hU) hE) hA]

/-- The signed sum over `U ⊆ E` of `en_U · ℓ` is `d(E) · ℓ`. -/
theorem usum_en {E' : Finset (E m n)} (hE : IsMatching E')
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) (ℓ : Poly p σ) :
    ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) * (C (enS p A H U) * ℓ) =
      C (wt (table (allowedProd (p := p) A H)) E') * ℓ := by
  rw [wt_allowedProd hE hA, map_sum, sum_mul]
  refine sum_congr rfl fun U _ => ?_
  rw [map_mul, map_pow, map_neg, map_one]
  ring

/-- **The sum over `|E| < k` returns `D`** on every matching, when `|H| < k`. -/
theorem trunc_allowedProd {M : Finset (E m n)} (hM : IsMatching M) (hk : H.card < k) :
    table (trunc k (table (allowedProd (p := p) A H))) M = table (allowedProd (p := p) A H) M :=
  eval_trunc _ hM fun _ _ hT =>
    wt_degree (lt_of_le_of_lt (allowedProd_degree A H) (lt_of_lt_of_le hk hT))

/-- The same, exactly, under the edge map: `Σ_{|E|<k} d(E) X_E = D` in the algebra. -/
theorem trunc_allowedProd_ev (hx : EdgeMap S x) (hk : H.card < k) :
    S.ev (rename x (trunc k (table (allowedProd (p := p) A H)))) =
      S.ev (rename x (allowedProd (p := p) A H)) := by
  rw [← sub_eq_zero, ← map_sub S.ev, ← map_sub]
  apply hx.identity (D := k)
  · exact (totalDegree_sub _ _).trans (max_le ((trunc_degree _ k).trans (by omega))
      ((allowedProd_degree A H).trans hk.le))
  · intro M hM _
    rw [table, map_sub, ← table, ← table, trunc_allowedProd hM hk, sub_self]

open TheoremP.SubsetInversion in
/-- **The coefficient of one seed**: from `f U ≡ X_U · en_U · ℓ` for every `U ⊆ E`, the
signed sum is `c(E) ≡ d(E) · X_E · ℓ`. -/
theorem c_dense_level {v : Alg (ZMod p) m n} {f : Finset (E m n) → Poly p σ} {ℓ : Poly p σ}
    {a : ℕ} {E' : Finset (E m n)} (hE : IsMatching E') (hA : ∀ w ∈ H, A w ⊆ edgesAt w)
    (hf : ∀ U ⊆ E', ZeroAt S v a
      (f U - rename x (mon U) * (C (enS p A H U) * ℓ))) :
    ZeroAt S v (a + E'.card) (c (fun T => rename x (mon T)) f E' -
      C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ)) := by
  have hdeg : ∀ T : Finset (E m n), (rename x (mon T : Poly p (E m n))).totalDegree ≤ T.card :=
    fun T => (totalDegree_rename_le _ _).trans (mon_degree T)
  have h := c_level (E := S) (v := v) (X := fun T => rename x (mon T : Poly p (E m n))) hdeg
    (f := f - fun U => rename x (mon U) * (C (enS p A H U) * ℓ)) (T := E') (ℓ := a)
    (fun U hU => hf U hU)
  rw [c_sub] at h
  have hg : ZeroAt S v (a + E'.card)
      (c (fun T => rename x (mon T : Poly p (E m n)))
        (fun U => rename x (mon U) * (C (enS p A H U) * ℓ)) E' -
      C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ)) := by
    refine ZeroAt.cube fun u hu => ?_
    rw [show C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ) =
      rename x (mon E') * (C (wt (table (allowedProd (p := p) A H)) E') * ℓ) by ring,
      ← usum_en hE hA ℓ, c, ← mul_sub, ← sum_sub_distrib, map_mul, map_sum, mul_sum]
    refine sum_eq_zero fun U hU => ?_
    have key : eval u (rename x (mon E' : Poly p (E m n))) *
        eval u (rename x (mon U : Poly p (E m n))) = eval u (rename x (mon E')) := by
      simp only [eval_rename, mon, map_prod, eval_X, Function.comp]
      rw [← prod_sdiff (mem_powerset.mp hU), mul_assoc, ← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun i _ => hu _
    have alg : ∀ s t e g : ZMod p, e * t = e → e * (s * (t * g) - s * g) = 0 := by
      intro s t e g h
      linear_combination (s * g) * h
    simp only [map_sub, map_mul]
    exact alg _ _ _ _ key
  have := h.add hg
  rwa [sub_add_sub_cancel] at this

open TheoremP.SubsetInversion in
/-- **The sum over the seeds returns the dense factor times `ℓ`**: the hypothesis `hY` of
`Board.bottom_mixed`, from the fixed-`U` comparisons. -/
theorem dense_sum_level {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (hk : H.card < k)
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) {f : Finset (E m n) → Finset (E m n) → Poly p σ}
    {ℓ : Poly p σ} {a : ℕ}
    (hf : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E', ZeroAt S v a
      (f E' U - rename x (mon U) * (C (enS p A H U) * ℓ))) :
    ZeroAt S v (a + k)
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          c (fun T => rename x (mon T)) (f E') E' -
        rename x (allowedProd (p := p) A H) * ℓ) := by
  have h1 : ZeroAt S v (a + k)
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          c (fun T => rename x (mon T)) (f E') E' -
        ∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ)) := by
    rw [← sum_sub_distrib]
    refine ZeroAt.sum fun E' hE' => ?_
    obtain ⟨hm, hc⟩ := (mem_filter.mp hE').2
    exact (c_dense_level hm hA (hf E' hm hc)).up (by omega)
  have h2 : ∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
        C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ) =
      rename x (trunc k (table (allowedProd (p := p) A H))) * ℓ := by
    rw [trunc, map_sum, sum_mul]
    refine sum_congr rfl fun E' _ => ?_
    rw [map_mul, rename_C]
    ring
  have h3 : ZeroAt S v (a + k) ((rename x (trunc k (table (allowedProd (p := p) A H))) -
      rename x (allowedProd (p := p) A H)) * ℓ) := by
    rw [ZeroAt, map_mul, map_sub, trunc_allowedProd_ev hx hk, sub_self, zero_mul]
    exact Submodule.zero_mem _
  rw [h2] at h1
  have := h1.add h3
  convert this using 1
  ring

end TheoremP.Mobius
