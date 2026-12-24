module

public import TheoremP.D9GateUnion

@[expose] public section

/-!
# Idempotence of every prefix gate (`hg` for `JoinLaw.booleanise`)

Prior art checked (22 Dec, 21:55 UTC): `D9Idem.gate_idem` (this seat) covers singletons only,
through `single_H2`; no file proves `g_F² ≡ g_F` for a multi-term family.

No induction over prefixes (which would add a level per term): each prefix gate is its own
tree's gate.  Per seed, the tree output is idempotent under `X_U` (`stage_idem`: partition
`X_U(1 − S − N) ≡ 0` and the self cross kill `X_U·S·N ≡ 0`, a success leaf's certificate being
killed by the same tree's failure leaves).  Then `g_union_cube` with `f = g = u = f̃_F` gives
`g_F ≡ 2g_F − g_F²` (`gate_idem_any`), with `hout` for the pair `(F, F)` as a named hypothesis
(the same open point as in `gate_union`).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **A stage tree's output is idempotent under its seed.** -/
theorem stage_idem (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ a c H : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hc : ∀ J ∈ F, J.C.card ≤ c) (fit : 2 * (k + c) + r₀ ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : r₀ + 2 * (k + H) ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U k F query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)))) := by
  set t := root Eset U k F query sat
  have hb := root_bh (p := p) (Eset := Eset) (U := U) (k := k) F query sat h1 hE hsat hquery
  have part := root_split_any hx Bd hv Eset U k F query sat hz hb.1 hb.2 fitH hF
  rw [anySucc_eq] at part
  have cert := succ_cert (v := v) hx Eset U k F query sat hz hc fit hF
    (fun ℓ => AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * ℓ * rename x P')) 1 t)
    (fun J hJ => root_failure_zeroAt hx hU k F query sat hJ v a)
  have cr := cross_kill (TTree.mcut k) x (anySuccess (p := p)) isFailure t t cert
    (root_deg_rename Eset U k F query sat) (root_deg_rename Eset U k F query sat)
  have ds := wlsum_degree (TTree.mcut k) x (anySuccess (p := p)) t (root_deg_rename Eset U k F query sat)
  have t1 := part.left (y := rename x (wlsum (TTree.mcut k) anySuccess 1 t)) ds le_rfl
  have h0 := (ZeroAt.cube (p := p) (by simp) : ZeroAt S v (a + k) (0 : Poly p σ)).sub (t1.add cr)
  convert h0 using 1
  ring

/-- **Every prefix gate is idempotent**: `g_F·g_F ≡ g_F` at level `L` for
`g_F = Σ_{A small} aG F A`, from `stage_idem` at every small seed through `g_union_cube`
with `f = g = u = f̃_F`.  `hout` for the pair `(F, F)` stays named. -/
theorem gate_idem_any (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) {a cC H L : ℕ}
    (hc : ∀ J ∈ F, J.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hL1 : a + k + k ≤ L) (hL2 : 2 * k ≤ L)
    (hF : ∀ U ∈ small k, ∀ T ∈ globalFamily U U k F query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hout : ∀ A ∈ small k, ∀ B ∈ small k, A ∪ B ∉ small k →
      ZeroAt S v L (aG (p := p) k query sat x F A * aG k query sat x F B)) :
    ZeroAt S v L ((∑ A ∈ small k, aG (p := p) k query sat x F A) *
      (∑ A ∈ small k, aG k query sat x F A) - ∑ A ∈ small k, aG k query sat x F A) := by
  set X : Finset (E m n) → Poly p σ := fun T => rename x (mon (K := ZMod p) T)
  have hcard : ∀ U ∈ small (m := m) (n := n) k, U.card < k := fun U hU => by
    simp only [small, mem_filter, mem_univ, true_and] at hU; exact hU.2
  have dfT : ∀ U, (fT (p := p) k query sat x F U).totalDegree ≤ k := fun U =>
    wlsum_degree _ x _ _ (root_deg_rename U U k F query sat)
  have dc : ∀ T ∈ small k, ∀ U ⊆ T,
      (c X (fT (p := p) k query sat x F) U).totalDegree ≤ 2 * k := fun T hT U hU =>
    (c_degree (mon_rename_degree x) fun _ _ => dfT _).trans
      (by have := hcard U (small_sub k hT hU); omega)
  have exact0 : ∀ T ∈ small k, ∀ U ⊆ T, ZeroAt S v 0
      (c X (fT (p := p) k query sat x F) U - aG k query sat x F U) := fun T hT U hU => by
    simp only [aG, if_pos (small_sub k hT hU)]; exact ZeroAt.cube (by intro u _; simp [X])
  have h := g_union_cube (boolMul_mon x) (mon_rename_degree x) (small k) (small k) subset_rfl
    (ℓ := a + k) (ℓ' := 0) (δ := 2 * k) (f := fT (p := p) k query sat x F)
    (g := fT (p := p) k query sat x F) (u := fT (p := p) k query sat x F)
    (af := aG k query sat x F) (ag := aG k query sat x F) (au := aG k query sat x F) ?_
    exact0 exact0 (fun T hT => exact0 T hT T subset_rfl) dc ?_
    (fun T hT => by have := hcard T hT; omega) (by omega) ?_ ?_ ?_ hout
  · convert h using 1; ring
  · intro T hT U hU
    have hUs := small_sub k hT hU
    have := stage_idem hx Bd hv (subset_refl U) k F query sat
      (mon_rename_degree x U |>.trans (hcard U hUs).le) hc fit h1
      ((hcard U hUs).le.trans hkH) hsat hquery fitH (hF U hUs)
    simp only [fT]
    convert this using 1; ring
  · intro T hT U hU
    simp only [aG, if_pos (small_sub k hT hU)]; exact dc T hT U hU
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

end TheoremP.Mobius.Leaves
