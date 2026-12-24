module

public import TheoremP.D9UnionStage

@[expose] public section

/-!
# Seed change for the stage trees (so the union law's `f` depends on `U` only)

Prior art checked (22 Dec, 21:42 UTC): `GradedUnionLaw.g_union` / `c_union_level` take
`f : Finset → Poly` depending on `U` only (MixedTransfer l. 20: one tree per matching `U`), while
`Stage.root E U k F` depends on the seed `E` too.  No file relates trees with different seeds.

* `tree_eq` (generic): two trees with partitions under `z` and mutual cross kills have
  `z·(s₁ − s₂) ≡ 0` at level `a + D`.
* `stage_seed`: for `U ⊆ V ⊆ T` and one family `F`,
  `X_T·(f_F(V, U) − f_F(T, U)) ≡ 0` at level `a + |T| + k`.  A success leaf's certificate is its
  winner's `en_U(J)·unhit C(J)`, which does not depend on the seed, and the failure leaves of
  either tree kill it (`root_failure_zeroAt`); facts under `X_V` are lifted by `X_{T∖V}`.
So `f̃_F(U) := f_F(U, U)` is seed-free and `X_T f_F(T, U) ≡ X_T f̃_F(U)` for every `T ⊇ U`.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset

variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {v : V}

/-- Two partitions and two cross kills give equality of the success sums. -/
theorem eq_alg {z s₁ n₁ s₂ n₂ : Poly p σ} {a D : ℕ}
    (ds₁ : s₁.totalDegree ≤ D) (ds₂ : s₂.totalDegree ≤ D)
    (p₁ : ZeroAt E v a (z * (1 - s₁ - n₁))) (p₂ : ZeroAt E v a (z * (1 - s₂ - n₂)))
    (c₁ : ZeroAt E v (a + D) (z * s₁ * n₂)) (c₂ : ZeroAt E v (a + D) (z * s₂ * n₁)) :
    ZeroAt E v (a + D) (z * (s₁ - s₂)) := by
  have t1 := p₂.left (y := s₁) ds₁ le_rfl
  have t2 := p₁.left (y := s₂) ds₂ le_rfl
  convert ((t1.add c₁).sub t2).sub c₂ using 1
  ring

end TheoremP.Graded

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded

variable {m n p : ℕ} [Fact p.Prime] {α : Type}
  (q : Poly p (E m n) → Poly p (E m n))
  {σ V : Type} [AddCommGroup V] [Module (ZMod p) V] {S : System p σ V} {v : V}
  (x : E m n → σ)

/-- **Equality of two trees' outputs** from partitions and mutual cross kills (generic). -/
theorem tree_eq {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (t₁ t₂ : TTree m n α)
    (d₁ : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 t₁)
    (d₂ : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 t₂)
    (p₁ : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 t₁) - rename x (wlsum q fw 1 t₁))))
    (p₂ : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 t₂) - rename x (wlsum q fw 1 t₂))))
    (s₁ : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 t₂) 1 t₁)
    (s₂ : AtLeaves q (fun l P => sw l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (z * (1 - ℓ) * rename x P) ∧
      AtLeaves q (fun b P' => fw b = 0 ∨ ZeroAt S v a (z * ℓ * rename x P')) 1 t₁) 1 t₂) :
    ZeroAt S v (a + D) (z * (rename x (wlsum q sw 1 t₁) - rename x (wlsum q sw 1 t₂))) :=
  eq_alg (wlsum_degree q x sw t₁ d₁) (wlsum_degree q x sw t₂ d₂) p₁ p₂
    (cross_kill q x sw fw t₁ t₂ s₁ d₁ d₂) (cross_kill q x sw fw t₂ t₁ s₂ d₂ d₁)

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

lemma mon_sdiff {Vs T : Finset (E m n)} (h : Vs ⊆ T) :
    (mon (K := ZMod p) T : Poly p (E m n)) = mon (T \ Vs) * mon Vs := by
  unfold mon; rw [prod_sdiff h]

/-- Lifting a fact under `X_V` to one under `X_T`, `V ⊆ T`. -/
lemma lift_seed {Vs T : Finset (E m n)} (h : Vs ⊆ T) {a : ℕ} {f : Poly p σ}
    (hf : ZeroAt S v a (rename x (mon (K := ZMod p) Vs) * f)) :
    ZeroAt S v (a + T.card) (rename x (mon (K := ZMod p) T) * f) := by
  have := hf.left (y := rename x (mon (K := ZMod p) (T \ Vs)))
    ((totalDegree_rename_le _ _).trans ((mon_degree _).trans (card_le_card sdiff_subset)))
    le_rfl
  rw [mon_sdiff (p := p) h, map_mul]
  convert this using 1; ring

/-- **Seed change**: for `U ⊆ V ⊆ T`, the trees of one family on seeds `V` and `T` have the same
existence-of-success output under `X_T`. -/
theorem stage_seed (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {U Vs T : Finset (E m n)} (hUV : U ⊆ Vs) (hVT : Vs ⊆ T) (k : ℕ)
    (F : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a c H : ℕ}
    (hc : ∀ J ∈ F, J.C.card ≤ c) (fit : 2 * (k + c) + T.card ≤ a)
    (h1 : 1 ≤ H) (hE : T.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : T.card + 2 * (k + H) ≤ a)
    (hFV : ∀ T' ∈ globalFamily Vs U k F query sat,
      ZeroAt S v (2 * T'.card) (rename x (mon (K := ZMod p) T')))
    (hFT : ∀ T' ∈ globalFamily T U k F query sat,
      ZeroAt S v (2 * T'.card) (rename x (mon (K := ZMod p) T'))) :
    ZeroAt S v (a + T.card + k) (rename x (mon T) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Vs U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root T U k F query sat)))) := by
  have hzT : (rename x (mon (K := ZMod p) T)).totalDegree ≤ T.card :=
    (totalDegree_rename_le _ _).trans (mon_degree _)
  have hzV : (rename x (mon (K := ZMod p) Vs)).totalDegree ≤ T.card :=
    (totalDegree_rename_le _ _).trans ((mon_degree _).trans (card_le_card hVT))
  have hEV : Vs.card ≤ H := (card_le_card hVT).trans hE
  have part : ∀ Es : Finset (E m n), Es.card ≤ H →
      (rename x (mon (K := ZMod p) Es)).totalDegree ≤ T.card →
      (∀ T' ∈ globalFamily Es U k F query sat,
        ZeroAt S v (2 * T'.card) (rename x (mon (K := ZMod p) T'))) →
      ZeroAt S v a (rename x (mon Es) *
        (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Es U k F query sat)) -
          rename x (wlsum (TTree.mcut k) isFailure 1 (root Es U k F query sat)))) := by
    intro Es hEs hz hF
    have hb := root_bh (p := p) (Eset := Es) (U := U) (k := k) F query sat h1 hEs hsat hquery
    rw [← anySucc_eq]
    exact root_split_any hx Bd hv Es U k F query sat hz hb.1 hb.2 fitH hF
  -- failure kills, at any level, under each seed
  have killV : ∀ J ∈ F, AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * (C (enU U J) * rename x (unhit J.C)) *
        rename x P')) 1 (root Vs U k F query sat) := fun J hJ =>
    AtLeaves.mono _ (fun _ _ h => h.imp_right fun h' => by
      have := lift_seed (x := x) hVT (f := C (enU U J) * rename x (unhit J.C) * rename x _)
        (by simpa [mul_assoc] using h')
      simpa [mul_assoc] using this) _ _
      (root_failure_zeroAt hx (hUV) k F query sat hJ v a)
  have killT : ∀ J ∈ F, AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * (C (enU U J) * rename x (unhit J.C)) *
        rename x P')) 1 (root T U k F query sat) := fun J hJ =>
    root_failure_zeroAt hx (hUV.trans hVT) k F query sat hJ v (a + T.card)
  have sV := succ_cert (v := v) hx Vs U k F query sat hzV hc fit hFV
    (fun ℓ => AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * ℓ * rename x P')) 1 (root T U k F query sat))
    killT
  have sT := succ_cert (v := v) hx T U k F query sat hzT hc fit hFT
    (fun ℓ => AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * ℓ * rename x P')) 1 (root Vs U k F query sat))
    killV
  refine tree_eq (TTree.mcut k) x anySuccess isFailure _ _
    (root_deg_rename Vs U k F query sat) (root_deg_rename T U k F query sat)
    (lift_seed (x := x) hVT (part Vs hEV hzV hFV)) ((part T hE hzT hFT).up (by omega)) ?_ ?_
  · refine AtLeaves.mono _ (fun l P h => h.imp_right fun ⟨ℓ, h1', h2'⟩ => ⟨ℓ, ?_, h2'⟩) _ _ sV
    have := lift_seed (x := x) hVT (f := (1 - ℓ) * rename x P) (by simpa [mul_assoc] using h1')
    simpa [mul_assoc] using this
  · exact AtLeaves.mono _ (fun l P h => h.imp_right fun ⟨ℓ, h1', h2'⟩ =>
      ⟨ℓ, h1'.up (by omega), h2'⟩) _ _ sT

end TheoremP.Mobius.Leaves
