module

public import TheoremP.D9Up
public import TheoremP.D9Kill

@[expose] public section

/-!
# The stage-tree identities with H2 in kill form (`D9Kill.KillF`)

Prior art checked (22 Dec, 22:35 UTC): `succ_cert`, `stage_union(_H2)`, `stage_seed`,
`stage_idem`, `stage_same` take H2 as `X_T ≡ 0` at `2|T|` on every member; nothing restates
them for the seeded, capped form (lead's ruling, 22:14 UTC).

Each is restated with `KillF … Eset (globalFamily Eset U k fam …) Dc e`, the members capped at
`Dc ≥ k + H, k + c` and the seed offset `e ≥ |Eset|` (`e = 2|Eset|` for the seeded form).  The
proofs are the originals with `succ_cert_K`/`root_split_any_K` (`D9Kill`) in place of
`succ_cert`/`root_split_any`; the fits read `2(k + c) + e ≤ a` and `2(k + H) + e ≤ a`.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **Success certificates, kill form.** -/
theorem succ_cert_K (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Dc e a c : ℕ}
    (hc : ∀ J ∈ family, J.C.card ≤ c) (hDc : k + c ≤ Dc) (fit : 2 * (k + c) + e ≤ a)
    (hK : KillF S x v Eset (globalFamily Eset U k family query sat) Dc e)
    (K : Poly p σ → Prop)
    (hK' : ∀ J ∈ family, K (C (enU U J) * rename x (unhit (p := p) J.C))) :
    AtLeaves (TTree.mcut k) (fun l P => anySuccess (p := p) l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (rename x (mon Eset) * (1 - ℓ) * rename x P) ∧ K ℓ)
      (1 : Poly p (E m n)) (root Eset U k family query sat) := by
  have hW := AtLeaves.forall (Q := fun (jJ : ℕ × Term m n) (l : Label m n) P =>
      family[jJ.1]? = some jJ.2 → (isSuccess (p := p) jJ.1 l = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U jJ.2) * rename x (unhit jJ.2.C)) *
          rename x P))) _ (fun jJ => by
      by_cases hJ : family[jJ.1]? = some jJ.2
      · have hmem : jJ.2 ∈ family := List.mem_of_getElem? hJ
        have hcJ := hc _ hmem
        exact AtLeaves.mono _ (fun _ _ h _ => h) _ _
          (winner_succ_k_K hx Eset U k family jJ.1 jJ.2 hJ query sat
            (le_trans (by omega) fit)
            (AtLeaves.mono _ (fun _ _ h _ => hK.mono h (by omega)) _ _
              (root_leaves_family Eset U k family query sat)))
      · exact AtLeaves.mono _ (fun _ _ _ h => absurd h hJ) _ _
          (root_labels (p := p) Eset U k family query sat))
  refine AtLeaves.mono _ (fun l P h => ?_) _ _
    (AtLeaves.and _ _ hW (root_labels (p := p) Eset U k family query sat))
  by_cases hs : anySuccess (p := p) l = 0
  · exact Or.inl hs
  right
  obtain ⟨j, hj⟩ := anySuccess_ne hs
  obtain ⟨J, hJ, -⟩ := h.2.1 j hj
  refine ⟨_, ?_, hK' J (List.mem_of_getElem? hJ)⟩
  rcases h.1 (j, J) hJ with h0 | h1
  · exfalso; simp [isSuccess, succW, hj] at h0
  · exact h1

/-- The partition under the seed, kill form. -/
theorem part_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (fam : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {Dc e a H : ℕ} (hEe : Eset.card ≤ e) (h1 : 1 ≤ H) (hE : Eset.card ≤ H)
    (hsat : ∀ st, (sat st).length ≤ H) (hquery : ∀ st J, (query st J).length ≤ H)
    (hDc : k + H ≤ Dc) (fitH : 2 * (k + H) + e ≤ a)
    (hK : KillF S x v Eset (globalFamily Eset U k fam query sat) Dc e) :
    ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k fam query sat)) -
        rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k fam query sat)))) := by
  have hb := root_bh (p := p) (Eset := Eset) (U := U) (k := k) fam query sat h1 hE hsat hquery
  rw [← anySucc_eq]
  exact root_split_any_K hx Bd hv Eset U k fam query sat hEe hb.1 hb.2 fitH
    (hK.mono subset_rfl hDc)

/-- **The tree union identity for the stage trees, kill form.** -/
theorem stage_union_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (F G : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Dc e a c H : ℕ} (hEe : Eset.card ≤ e)
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ c) (hDc : k + c ≤ Dc) (hDH : k + H ≤ Dc)
    (fit : 2 * (k + c) + e ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hFF : KillF S x v Eset (globalFamily Eset U k F query sat) Dc e)
    (hFG : KillF S x v Eset (globalFamily Eset U k G query sat) Dc e)
    (hFU : KillF S x v Eset (globalFamily Eset U k (F ++ G) query sat) Dc e) :
    ZeroAt S v (a + 2 * k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k (F ++ G) query sat)) -
        (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) +
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat)) -
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
            rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat))))) := by
  have part := fun fam (h : KillF S x v Eset (globalFamily Eset U k fam query sat) Dc e) =>
    part_K hx Bd hv Eset U k fam query sat hEe h1 hE hsat hquery hDH fitH h
  have kill : ∀ (fam : List (Term m n)) (J : Term m n), J ∈ fam →
      AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (C (enU U J) * rename x (unhit J.C)) *
          rename x P')) 1 (root Eset U k fam query sat) :=
    fun fam J hJ => root_failure_zeroAt hx hU k fam query sat hJ v a
  refine tree_union (TTree.mcut k) x anySuccess isFailure _ _ _
    (root_deg_rename Eset U k _ query sat) (root_deg_rename Eset U k _ query sat)
    (root_deg_rename Eset U k _ query sat) (part _ hFU) (part _ hFF) (part _ hFG) ?_ ?_ ?_
  · exact succ_cert_K hx Eset U k F query sat (fun J hJ => hc J (List.mem_append_left _ hJ))
      hDc fit hFF _ fun J hJ => kill _ J (List.mem_append_left _ hJ)
  · exact succ_cert_K hx Eset U k G query sat (fun J hJ => hc J (List.mem_append_right _ hJ))
      hDc fit hFG _ fun J hJ => kill _ J (List.mem_append_right _ hJ)
  · refine succ_cert_K hx Eset U k (F ++ G) query sat hc hDc fit hFU _ fun J hJ => ?_
    rcases List.mem_append.mp hJ with h | h
    · exact Or.inl (kill F J h)
    · exact Or.inr (kill G J h)

/-- **Seed change, kill form**: for `U ⊆ V ⊆ T`. -/
theorem stage_seed_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {U Vs T : Finset (E m n)} (hUV : U ⊆ Vs) (hVT : Vs ⊆ T) (k : ℕ)
    (F : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Dc e a c H : ℕ} (hTe : T.card ≤ e)
    (hc : ∀ J ∈ F, J.C.card ≤ c) (hDc : k + c ≤ Dc) (hDH : k + H ≤ Dc)
    (fit : 2 * (k + c) + e ≤ a)
    (h1 : 1 ≤ H) (hE : T.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hFV : KillF S x v Vs (globalFamily Vs U k F query sat) Dc e)
    (hFT : KillF S x v T (globalFamily T U k F query sat) Dc e) :
    ZeroAt S v (a + T.card + k) (rename x (mon T) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Vs U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root T U k F query sat)))) := by
  have hEV : Vs.card ≤ H := (card_le_card hVT).trans hE
  have hVe : Vs.card ≤ e := (card_le_card hVT).trans hTe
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
  have sV := succ_cert_K (v := v) hx Vs U k F query sat hc hDc fit hFV
    (fun ℓ => AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * ℓ * rename x P')) 1 (root T U k F query sat))
    killT
  have sT := succ_cert_K (v := v) hx T U k F query sat hc hDc fit hFT
    (fun ℓ => AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v (a + T.card) (rename x (mon T) * ℓ * rename x P')) 1 (root Vs U k F query sat))
    killV
  refine tree_eq (TTree.mcut k) x anySuccess isFailure _ _
    (root_deg_rename Vs U k F query sat) (root_deg_rename T U k F query sat)
    (lift_seed (x := x) hVT
      (part_K hx Bd hv Vs U k F query sat hVe h1 hEV hsat hquery hDH fitH hFV))
    ((part_K hx Bd hv T U k F query sat hTe h1 hE hsat hquery hDH fitH hFT).up (by omega)) ?_ ?_
  · refine AtLeaves.mono _ (fun l P h => h.imp_right fun ⟨ℓ, h1', h2'⟩ => ⟨ℓ, ?_, h2'⟩) _ _ sV
    have := lift_seed (x := x) hVT (f := (1 - ℓ) * rename x P) (by simpa [mul_assoc] using h1')
    simpa [mul_assoc] using this
  · exact AtLeaves.mono _ (fun l P h => h.imp_right fun ⟨ℓ, h1', h2'⟩ =>
      ⟨ℓ, h1'.up (by omega), h2'⟩) _ _ sT

/-- **A stage tree's output is idempotent under its seed, kill form.** -/
theorem stage_idem_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {Dc e a c H : ℕ} (hEe : Eset.card ≤ e)
    (hc : ∀ J ∈ F, J.C.card ≤ c) (hDc : k + c ≤ Dc) (hDH : k + H ≤ Dc)
    (fit : 2 * (k + c) + e ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hF : KillF S x v Eset (globalFamily Eset U k F query sat) Dc e) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)))) := by
  set t := root Eset U k F query sat
  have part := part_K hx Bd hv Eset U k F query sat hEe h1 hE hsat hquery hDH fitH hF
  have cert := succ_cert_K (v := v) hx Eset U k F query sat hc hDc fit hF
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

/-- **Same members, same output, kill form.** -/
theorem stage_same_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F₁ F₂ : List (Term m n))
    (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {Dc e a c H : ℕ} (hEe : Eset.card ≤ e)
    (hc : ∀ J ∈ F₁, J.C.card ≤ c) (hDc : k + c ≤ Dc) (hDH : k + H ≤ Dc)
    (fit : 2 * (k + c) + e ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hF₁ : KillF S x v Eset (globalFamily Eset U k F₁ query sat) Dc e)
    (hF₂ : KillF S x v Eset (globalFamily Eset U k F₂ query sat) Dc e) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₁ query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₂ query sat)))) := by
  have part := fun fam (h : KillF S x v Eset (globalFamily Eset U k fam query sat) Dc e) =>
    part_K hx Bd hv Eset U k fam query sat hEe h1 hE hsat hquery hDH fitH h
  have kill : ∀ (fam : List (Term m n)) (J : Term m n), J ∈ fam →
      AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (C (enU U J) * rename x (unhit J.C)) *
          rename x P')) 1 (root Eset U k fam query sat) :=
    fun fam J hJ => root_failure_zeroAt hx hU k fam query sat hJ v a
  exact tree_eq (TTree.mcut k) x anySuccess isFailure _ _
    (root_deg_rename Eset U k F₁ query sat) (root_deg_rename Eset U k F₂ query sat)
    (part F₁ hF₁) (part F₂ hF₂)
    (succ_cert_K hx Eset U k F₁ query sat hc hDc fit hF₁ _ fun J hJ => kill F₂ J (h12 J hJ))
    (succ_cert_K hx Eset U k F₂ query sat (fun J hJ => hc J (h21 J hJ)) hDc fit hF₂ _
      fun J hJ => kill F₁ J (h21 J hJ))

end TheoremP.Mobius.Leaves
