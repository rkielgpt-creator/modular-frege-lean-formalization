module

public import TheoremP.D9PrefixIdem
public import TheoremP.D9Join

@[expose] public section

/-!
# The upper equation of the odd side: `(1 − g_F)·g_{[J]} ≡ 0` for `J ∈ F`

Prior art checked (22 Dec, 22:00 UTC): `D9Join.union_up` takes `g_F ≡ g_F + g_G − g_F g_G`;
no file derives it for the stage-tree gates.

* `stage_same`: two families with the same members give the same tree output under the seed
  (`tree_eq`: each success certificate is killed by the other tree's failure leaves).
* `c_level_cube`: `c_X h T ≡ 0` from `X_U·h(U) ≡ 0` for `U ⊆ T` (`X` Boolean-multiplicative).
* `gate_same`: hence the gates agree: `g_{F'} ≡ g_F`.
* `gate_up`: with `F' = F ++ [J]`, `J ∈ F`, and `gate_union` for `(F, [J])`,
  `(1 − g_F)·g_{[J]} ≡ 0` (`union_up`).  `hout` for `(F, [J])` stays named.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset TheoremP.SubsetInversion
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq ι] {E : System p σ V} {v : V} {X : Finset ι → Poly p σ}

theorem c_level_cube (hX : BoolMul X) (hdeg : ∀ T, (X T).totalDegree ≤ T.card)
    {h : Finset ι → Poly p σ} {T : Finset ι} {ℓ : ℕ}
    (hh : ∀ U ⊆ T, ZeroAt E v ℓ (X U * h U)) : ZeroAt E v (ℓ + T.card) (c X h T) := by
  unfold c
  rw [mul_sum]
  refine ZeroAt.sum fun U hU => ?_
  have k1 : ZeroAt E v (ℓ + T.card) (X T * (X U * h U)) :=
    (hh U (mem_powerset.mp hU)).left (hdeg T) le_rfl
  have k2 := sub_cube (E := E) (v := v) (L := ℓ + T.card) hX (mem_powerset.mp hU) (h U)
  have k3 := (k1.sub k2).left (j := ℓ + T.card) (a := 0) (y := (-1 : Poly p σ) ^ (T.card - U.card))
    (sign_degree _) (by omega)
  convert k3 using 1; ring

end TheoremP.Graded

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **Same members, same output.** -/
theorem stage_same (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F₁ F₂ : List (Term m n))
    (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ a c H : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hc : ∀ J ∈ F₁, J.C.card ≤ c) (fit : 2 * (k + c) + r₀ ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : r₀ + 2 * (k + H) ≤ a)
    (hF₁ : ∀ T ∈ globalFamily Eset U k F₁ query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hF₂ : ∀ T ∈ globalFamily Eset U k F₂ query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₁ query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₂ query sat)))) := by
  have part : ∀ fam : List (Term m n), (∀ T ∈ globalFamily Eset U k fam query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) →
      ZeroAt S v a (rename x (mon Eset) *
        (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k fam query sat)) -
          rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k fam query sat)))) := by
    intro fam hF
    have hb := root_bh (p := p) (Eset := Eset) (U := U) (k := k) fam query sat h1 hE hsat hquery
    rw [← anySucc_eq]
    exact root_split_any hx Bd hv Eset U k fam query sat hz hb.1 hb.2 fitH hF
  have kill : ∀ (fam : List (Term m n)) (J : Term m n), J ∈ fam →
      AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (C (enU U J) * rename x (unhit J.C)) *
          rename x P')) 1 (root Eset U k fam query sat) :=
    fun fam J hJ => root_failure_zeroAt hx hU k fam query sat hJ v a
  exact tree_eq (TTree.mcut k) x anySuccess isFailure _ _
    (root_deg_rename Eset U k F₁ query sat) (root_deg_rename Eset U k F₂ query sat)
    (part F₁ hF₁) (part F₂ hF₂)
    (succ_cert hx Eset U k F₁ query sat hz hc fit hF₁ _ fun J hJ => kill F₂ J (h12 J hJ))
    (succ_cert hx Eset U k F₂ query sat hz (fun J hJ => hc J (h21 J hJ)) fit hF₂ _
      fun J hJ => kill F₁ J (h21 J hJ))

/-- **Gates of families with the same members agree.** -/
theorem gate_same (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F₁ F₂ : List (Term m n)) (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    {a cC H : ℕ} (hc : ∀ J ∈ F₁, J.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hF₁ : ∀ U ∈ small k, ∀ T ∈ globalFamily U U k F₁ query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hF₂ : ∀ U ∈ small k, ∀ T ∈ globalFamily U U k F₂ query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + 2 * k) (∑ A ∈ small k, aG (p := p) k query sat x F₁ A -
      ∑ A ∈ small k, aG k query sat x F₂ A) := by
  have hcard : ∀ U ∈ small (m := m) (n := n) k, U.card < k := fun U hU => by
    simp only [small, mem_filter, mem_univ, true_and] at hU; exact hU.2
  rw [← sum_sub_distrib]
  refine ZeroAt.sum fun A hA => ?_
  simp only [aG, if_pos hA, ← c_sub]
  refine (c_level_cube (ℓ := a + k) (boolMul_mon x) (mon_rename_degree x) fun U hU => ?_).up
    (by have := hcard A hA; omega)
  have hUs := small_sub k hA hU
  exact stage_same hx Bd hv (subset_refl U) k F₁ F₂ h12 h21 query sat
    (mon_rename_degree x U |>.trans (hcard U hUs).le) hc fit h1 ((hcard U hUs).le.trans hkH)
    hsat hquery fitH (hF₁ U hUs) (hF₂ U hUs)

/-- **The upper equation**: `(1 − g_F)·g_{[J]} ≡ 0` for `J ∈ F`. -/
theorem gate_up (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) (J : Term m n) (hJ : J ∈ F) {a cC H L : ℕ}
    (hc : ∀ J' ∈ F, J'.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hL1 : a + 2 * k + k ≤ L) (hL2 : 2 * k ≤ L)
    (hF : ∀ fam ∈ [F, [J], F ++ [J]], ∀ U ∈ small k, ∀ T ∈ globalFamily U U k fam query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hout : ∀ A ∈ small k, ∀ B ∈ small k, A ∪ B ∉ small k →
      ZeroAt S v L (aG (p := p) k query sat x F A * aG k query sat x [J] B)) :
    ZeroAt S v L ((1 - ∑ A ∈ small k, aG (p := p) k query sat x F A) *
      ∑ A ∈ small k, aG k query sat x [J] A) := by
  have hc' : ∀ J' ∈ F ++ [J], J'.C.card ≤ cC := fun J' h' => by
    rcases List.mem_append.mp h' with h | h
    · exact hc J' h
    · rw [List.mem_singleton.mp h]; exact hc J hJ
  have hU := gate_union k query sat hx Bd hv F [J] hc' fit h1 hkH hsat hquery fitH hL1 hL2 hF hout
  have hS := gate_same hx Bd hv k query sat (F ++ [J]) F
    (fun J' h' => by
      rcases List.mem_append.mp h' with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact hJ)
    (fun J' h' => List.mem_append_left _ h') hc' fit h1 hkH hsat hquery fitH
    (hF _ (by simp)) (hF _ (by simp))
  have h2 := (hS.up (show a + 2 * k ≤ L by omega)).sub hU
  have := D9.union_up (gF := ∑ A ∈ small k, aG (p := p) k query sat x F A)
    (gG := ∑ A ∈ small k, aG (p := p) k query sat x [J] A) (e := 2 * k) (E := S) (v := v) (s := L)
    (by
      have hcard : ∀ U ∈ small (m := m) (n := n) k, U.card < k := fun U hU => by
        simp only [small, mem_filter, mem_univ, true_and] at hU; exact hU.2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun A hA' => ?_)
      simp only [aG, if_pos hA']
      refine (c_degree (mon_rename_degree x) fun U _ =>
        wlsum_degree _ x _ _ (root_deg_rename U U k F query sat)).trans ?_
      have := hcard A hA'; omega)
    (by
      have h3 := (ZeroAt.cube (p := p) (by simp) : ZeroAt S v L (0 : Poly p σ)).sub h2
      convert h3 using 1; ring)
  exact this

end TheoremP.Mobius.Leaves
