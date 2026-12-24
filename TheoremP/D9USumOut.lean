module

public import TheoremP.D9USum
public import TheoremP.D9Out

@[expose] public section

/-!
# The U-sum link against the tree's fixed-`(E, U)` output `fOut` (port items 5–6)

`dense_sum_level` (`D9USum`) with the second Lean seat's `Leaves.fOut` (`D9Out`) in place of
the parameter: if every fixed-`(E, U)` success-`j` output satisfies the comparison
`fOut E U ≡ X_U · en_U · ℓ` at level `a` (MixedTransfer l. 83), then the signed output

  `Y = Σ_{|E|<k} X_E Σ_{U ⊆ E} (−1)^{|E|−|U|} fOut E U`

satisfies `Y ≡ D · ℓ` at level `a + k`, which is `hY` of `Board.bottom_mixed` with
`D = allowedProd A H`.  The tree's own cut parameter `kt` is independent of the seed bound `k`.

Open after this: the comparison hypothesis `hf` itself (the leaf facts of `D9Leaves` summed
over the tree).

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {A : Vtx m n → Finset (E m n)} {H : Finset (Vtx m n)}

/-- **`hY` of `Board.bottom_mixed` from the fixed-`(E, U)` comparisons of the stage tree.** -/
theorem out_sum_level {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (hk : H.card < k)
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) (kt : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (j : ℕ) {ℓ : Poly p σ} {a : ℕ}
    (hf : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E', ZeroAt S v a
      (rename x (Leaves.fOut (p := p) E' U kt family query sat j) -
        rename x (mon U) * (C (enS p A H U) * ℓ))) :
    ZeroAt S v (a + k)
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt family query sat j) -
        rename x (allowedProd (p := p) A H) * ℓ) :=
  dense_sum_level hx hk hA
    (f := fun E' U => rename x (Leaves.fOut (p := p) E' U kt family query sat j)) hf

/-! ## The same under the outside factor `X_E`

The leaf facts of the fixed-`(E, U)` tree hold under the outside factor `z₀ = X_E`
(`fail_exact` is stated for `mon Eset * acc * …`).  So the comparison is naturally
`X_E · (f U − en_U · ℓ) ≡ 0`, without `X_U` (which `X_E` absorbs) and with no loss of level. -/

open TheoremP.SubsetInversion in
/-- One seed, comparison under `X_E`: `c(E) ≡ d(E) · X_E · ℓ` at the **same** level. -/
theorem c_dense_under {v : Alg (ZMod p) m n} {f : Finset (E m n) → Poly p σ} {ℓ : Poly p σ}
    {a : ℕ} {E' : Finset (E m n)} (hE : IsMatching E') (hA : ∀ w ∈ H, A w ⊆ edgesAt w)
    (hf : ∀ U ⊆ E', ZeroAt S v a
      (rename x (mon E') * (f U - C (enS p A H U) * ℓ))) :
    ZeroAt S v a (c (fun T => rename x (mon T)) f E' -
      C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ)) := by
  have e : c (fun T => rename x (mon T : Poly p (E m n))) f E' -
      C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ) =
      ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
        (rename x (mon E') * (f U - C (enS p A H U) * ℓ)) := by
    rw [show C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ) =
      rename x (mon E') * (C (wt (table (allowedProd (p := p) A H)) E') * ℓ) by ring,
      ← usum_en hE hA ℓ, c, ← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    ring
  rw [e]
  exact ZeroAt.sum fun U hU =>
    (hf U (mem_powerset.mp hU)).left (sign_degree _) (by omega)

open TheoremP.SubsetInversion in
/-- **`hY` of `Board.bottom_mixed` from the comparisons under `X_E`**, at the same level. -/
theorem out_sum_under {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (hk : H.card < k)
    (hA : ∀ w ∈ H, A w ⊆ edgesAt w) (kt : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (j : ℕ) {ℓ : Poly p σ} {a : ℕ}
    (hf : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E', ZeroAt S v a
      (rename x (mon E') * (rename x (Leaves.fOut (p := p) E' U kt family query sat j) -
        C (enS p A H U) * ℓ))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt family query sat j) -
        rename x (allowedProd (p := p) A H) * ℓ) := by
  have h1 : ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          c (fun T => rename x (mon T))
            (fun U => rename x (Leaves.fOut (p := p) E' U kt family query sat j)) E' -
        ∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ)) := by
    rw [← sum_sub_distrib]
    refine ZeroAt.sum fun E' hE' => ?_
    obtain ⟨hm, hc⟩ := (mem_filter.mp hE').2
    exact c_dense_under hm hA (hf E' hm hc)
  have h2 : ∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
        C (wt (table (allowedProd (p := p) A H)) E') * (rename x (mon E') * ℓ) =
      rename x (trunc k (table (allowedProd (p := p) A H))) * ℓ := by
    rw [trunc, map_sum, sum_mul]
    refine sum_congr rfl fun E' _ => ?_
    rw [map_mul, rename_C]
    ring
  have h3 : ZeroAt S v a ((rename x (trunc k (table (allowedProd (p := p) A H))) -
      rename x (allowedProd (p := p) A H)) * ℓ) := by
    rw [ZeroAt, map_mul, map_sub, trunc_allowedProd_ev hx hk, sub_self, zero_mul]
    exact Submodule.zero_mem _
  rw [h2] at h1
  have := h1.add h3
  simp only [c] at this
  convert this using 1
  ring

/-! ## The comparison from leaf facts (one output against one child)

For any weighted tree: if the success-weight leaves are killed by `z · (1 − B)`, the other
leaves by `z · B`, and `z · B · (1 − lsum) ≡ 0` (the truncation identity, root value `1`),
then `z · (wlsum − B) ≡ 0` at the same level.  With `z = X_E`, `B = en_U · ℓ` and the tree
`Stage.root`, the conclusion is the hypothesis `hf` of `out_sum_under`. -/

open Leaves in
theorem compare_of_leaves {v : Alg (ZMod p) m n} {α : Type}
    (q : Poly p (E m n) → Poly p (E m n)) (w : α → ZMod p) (t : TTree m n α)
    (acc₀ : Poly p (E m n)) (z B : Poly p σ) {a : ℕ}
    (succ : AtLeaves q (fun l P => w l = 0 ∨ ZeroAt S v a (z * (1 - B) * rename x P)) acc₀ t)
    (rest : AtLeaves q (fun l P => (fun l => 1 - w l) l = 0 ∨
      ZeroAt S v a (z * B * rename x P)) acc₀ t)
    (tot : ZeroAt S v a (z * B * (1 - rename x (TTree.lsum q acc₀ t)))) :
    ZeroAt S v a (z * (rename x (wlsum q w acc₀ t) - B)) := by
  have h1 := wlsum_zeroAt q x w t acc₀ succ
  have h2 := wlsum_zeroAt q x (fun l => 1 - w l) t acc₀ rest
  have hsum : wlsum q w acc₀ t + wlsum q (fun l => 1 - w l) acc₀ t = TTree.lsum q acc₀ t := by
    rw [← wlsum_add, ← wlsum_one]
    congr 1
    funext l
    simp
  have e : z * (rename x (wlsum q w acc₀ t) - B) =
      z * (1 - B) * rename x (wlsum q w acc₀ t) -
        z * B * rename x (wlsum q (fun l => 1 - w l) acc₀ t) -
        z * B * (1 - rename x (TTree.lsum q acc₀ t)) := by
    rw [← hsum, map_add]
    ring
  rw [e]
  exact (h1.sub h2).sub tot

/-- **The hypothesis `hf` of `out_sum_under` for one seed and one `U`**, from the leaf facts of
the fixed-`(E, U)` stage tree and its truncation identity. -/
theorem hf_of_leaves {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (kt : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (j : ℕ) (en : ZMod p) (ℓ : Poly p σ) {a : ℕ}
    (succ : Leaves.AtLeaves (TTree.mcut kt) (fun l P => Leaves.isSuccess (p := p) j l = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * (1 - C en * ℓ) * rename x P)) 1
      (root Eset U kt family query sat))
    (rest : Leaves.AtLeaves (TTree.mcut kt) (fun l P =>
      (fun l => 1 - Leaves.isSuccess (p := p) j l) l = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * (C en * ℓ) * rename x P)) 1
      (root Eset U kt family query sat))
    (tot : ZeroAt S v a (rename x (mon Eset) * (C en * ℓ) *
      (1 - rename x (TTree.lsum (TTree.mcut kt) 1 (root Eset U kt family query sat))))) :
    ZeroAt S v a (rename x (mon Eset) *
      (rename x (Leaves.fOut (p := p) Eset U kt family query sat j) - C en * ℓ)) :=
  compare_of_leaves (TTree.mcut kt) (Leaves.isSuccess j) _ 1 _ _ succ rest tot

/-! ## The singleton instantiation (the one to use)

**Do not use `out_sum_level`/`out_sum_under` with a multi-term family and a fixed index `j`.**
The hand proof's `f_{{i},U}` is the output of the tree run on the singleton family `{J_i}`
alone (MixedTransfer l. 18–20; referee, `audits/d9-leaf-target.md`, addendum): in a multi-term
tree a success-`i` leaf does not kill `en_U(J_j) ℓ_j` for `j > i`, so the comparison `hf` is
false there in general.  Prefix families are separate trees, joined by the union law. -/

/-- **`hY` of `Board.bottom_mixed` for one term `J`**, from the singleton tree `[J]` (success
index `0`) and the comparisons under `X_E`. -/
theorem out_sum_single {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (J : Term m n)
    (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w) (kt : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {ℓ : Poly p σ} {a : ℕ}
    (hf : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E', ZeroAt S v a
      (rename x (mon E') * (rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        C (enS p J.A J.H U) * ℓ))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * ℓ) :=
  out_sum_under hx hk hA kt [J] query sat 0 hf

/-- The same directly from the three leaf-level inputs of every fixed-`(E, U)` singleton
tree (`hf_of_leaves`). -/
theorem single_of_leaves {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (J : Term m n)
    (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w) (kt : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {ℓ : Poly p σ} {a : ℕ}
    (succ : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun l P => Leaves.isSuccess (p := p) 0 l = 0 ∨
        ZeroAt S v a (rename x (mon E') * (1 - C (enS p J.A J.H U) * ℓ) * rename x P)) 1
        (root E' U kt [J] query sat))
    (rest : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun l P =>
        (fun l => 1 - Leaves.isSuccess (p := p) 0 l) l = 0 ∨
        ZeroAt S v a (rename x (mon E') * (C (enS p J.A J.H U) * ℓ) * rename x P)) 1
        (root E' U kt [J] query sat))
    (tot : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ZeroAt S v a (rename x (mon E') * (C (enS p J.A J.H U) * ℓ) *
        (1 - rename x (TTree.lsum (TTree.mcut kt) 1 (root E' U kt [J] query sat))))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * ℓ) :=
  out_sum_single hx J hk hA kt query sat fun E' hm hc U hU =>
    hf_of_leaves E' U kt [J] query sat 0 _ ℓ (succ E' hm hc U hU) (rest E' hm hc U hU)
      (tot E' hm hc U hU)

end TheoremP.Mobius
