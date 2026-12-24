module

public import TheoremP.D9StageK

@[expose] public section

/-!
# Per-edge success kills: the stage identities with no `|C(J)|` in any fit

Prior art checked (22 Dec, 22:42 UTC): `D9Kill.winner_succ_K` / `D9StageK.succ_cert_K` compare a
success leaf with the term value `en_U(J)·∏_{c ∈ C(J)}(1 − X_c)`, of degree `|C(J)|`; every
stage law then carries `|C(J)| ≤ c` and the fit `2(k + c) + e ≤ a`.  The hand proof never forms
that product (MixedTransfer, leaf comparison: "multiplying by any free edge of `C_i` gives zero
at level `6h`", and "a success leaf for `F` times a failure leaf for `G` vanishes … distribute
over the monomials of the failure leaf, each carrying the hit").  Nothing on main or on the port
branches states the per-edge form.  Port mismatch, not a hand-proof gap (lead, 22:40 UTC).

* `pair_kill`: a success leaf `acc` (all of `C` tested absent) times any `P'` whose table, under
  the seed, vanishes on every matching missing `C`, is killed at `2(k + 1) + e + deg P'`.  The
  proof expands `X_E·P'` in matching monomials `X_T`; each nonzero one contains `E` and a hit
  `c ∈ C`, and `acc·X_c` is the one-edge case of `c_half_K` (degree `k + 1`).
* `succ_kill_K`: every success leaf of a stage tree carries this kill (`SuccKill`) for its winner.
* `cross_kill_P`, `triple_kill_P`, `tree_union_P`, `tree_eq_P`: the tree algebra from leaf-pair
  kills, with no certificate `ℓ`.
* `stage_union_P`, `stage_seed_P`, `stage_idem_P`, `stage_same_P`: the `_K` laws without
  `hc`, `c`, `fit`; only `fitH : 2(k + H) + e ≤ a` and `1 ≤ H` remain.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

lemma table_mon' (T M : Finset (E m n)) :
    table (mon (K := ZMod p) T : Poly p (E m n)) M = if T ⊆ M then 1 else 0 := by
  unfold table mon
  rw [map_prod]
  simp only [eval_X, point]
  rw [prod_boole]
  rfl

lemma table_unhit (Cs M : Finset (E m n)) :
    table (unhit (p := p) Cs) M = ∏ c ∈ Cs, (1 - if c ∈ M then 1 else 0) := by
  rw [unhit, table, map_prod]
  simp only [map_sub, map_one, eval_X, point]

/-- **The leaf-pair kill.** -/
theorem pair_kill (hx : EdgeMap S x) {Es P B Cs : Finset (E m n)} {k e dP j : ℕ}
    {acc P' : Poly p (E m n)}
    (ha : Above P acc) (hw : Within (P ∪ B) acc) (hCB : Cs ⊆ B)
    (hoff : ∀ c ∈ Cs, SmallOff c k acc) (hacc : acc.totalDegree ≤ k)
    (hK : KillF S x v Es (allSupports k P B) (k + 1) e)
    (hP' : P'.totalDegree ≤ dP)
    (hf : ∀ M, IsMatching M → table (mon Es * P' * unhit (p := p) Cs) M = 0)
    (fit : 2 * (k + 1) + e + dP ≤ j) :
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * rename x acc * rename x P') := by
  have hdg : (mon (K := ZMod p) Es * P').totalDegree ≤ Es.card + dP :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (mon_degree _) hP')
  have e0 : rename x (mon (K := ZMod p) Es) * rename x acc * rename x P' =
      rename x acc * rename x (mon (K := ZMod p) Es * P') := by rw [map_mul]; ring
  rw [e0]
  suffices h : ZeroAt S v j (rename x acc *
      rename x (rebuild (table (mon (K := ZMod p) Es * P')))) by
    unfold ZeroAt at h ⊢
    rwa [map_mul, ← ev_rebuild S x, ← map_mul] at h
  rw [rebuild, map_sum, mul_sum]
  refine ZeroAt.sum fun T _ => ?_
  by_cases hm : IsMatching T
  swap
  · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]
  by_cases hw' : wt (table (mon (K := ZMod p) Es * P')) T = 0
  · simp [hw', ZeroAt]
  obtain ⟨V, hVT, hV⟩ := wt_witness hw'
  have hVm : IsMatching V := hm.mono hVT
  have hEV : Es ⊆ V := by
    by_contra h; apply hV; rw [table_mul, table_mon', if_neg h, zero_mul]
  have hu : table (unhit (p := p) Cs) V = 0 := by
    have := hf V hVm
    rw [table_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hV
  obtain ⟨c, hcC, hcV⟩ : ∃ c ∈ Cs, c ∈ V := by
    rw [table_unhit, prod_eq_zero_iff] at hu
    obtain ⟨c, hc, h0⟩ := hu
    refine ⟨c, hc, ?_⟩
    by_contra h; simp [h] at h0
  have hEsT : Es ⊆ T := hEV.trans hVT
  have hcT : c ∈ T := hVT hcV
  have hT : T.card ≤ Es.card + dP := by
    by_contra h; exact hw' (wt_degree (by omega))
  set R := (T \ Es).erase c with hRdef
  have hR : R.card ≤ dP := by
    have h1 := card_sdiff_add_card_eq_card hEsT
    have h2 : R.card ≤ (T \ Es).card := card_le_card (erase_subset _ _)
    omega
  set w := wt (table (mon (K := ZMod p) Es * P')) T
  have hd : (acc * diffY (p := p) {c}).totalDegree ≤ k + 1 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hacc ((diffY_degree _).trans (by simp)))
  have hz : (rename x (C w * mon (K := ZMod p) R)).totalDegree ≤ dP :=
    (totalDegree_rename_le _ _).trans ((totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]; exact (mon_degree _).trans hR))
  have key := c_half_K (Es := Es) (k := k) (r := dP) (j := j) hx ha hw
    (C := {c}) (singleton_subset_iff.2 (hCB hcC))
    (fun c' hc' => by rw [mem_singleton.1 hc']; exact hoff c hcC) hK hd hz fit
  have hiff : ∀ M : Finset (E m n), T ⊆ M ↔ Es ⊆ M ∧ R ⊆ M ∧ c ∈ M := by
    intro M
    constructor
    · intro h; exact ⟨hEsT.trans h, (erase_subset _ _).trans (sdiff_subset.trans h), h hcT⟩
    · rintro ⟨h1, h2, h3⟩ y hy
      by_cases hyE : y ∈ Es
      · exact h1 hyE
      by_cases hyc : y = c
      · rw [hyc]; exact h3
      exact h2 (mem_erase.2 ⟨hyc, mem_sdiff.2 ⟨hy, hyE⟩⟩)
  have htab : table (acc * (C w * mon (K := ZMod p) T)) =
      table (mon (K := ZMod p) Es * (C w * mon R) * (acc * diffY (p := p) {c})) := by
    funext M
    have tC : ∀ a : ZMod p, table (C a : Poly p (E m n)) M = a := fun a => by simp [table]
    simp only [table_mul, table_mon', table_diffY, prod_singleton, tC]
    by_cases h1 : Es ⊆ M <;> by_cases h2 : R ⊆ M <;> by_cases h3 : c ∈ M <;>
      simp [h1, h2, h3, hiff M] <;> ring
  unfold ZeroAt at key ⊢
  have e1 : rename x acc * rename x (C w * mon (K := ZMod p) T) =
      rename x (acc * (C w * mon (K := ZMod p) T)) := by simp only [map_mul]
  have e2 : rename x (mon (K := ZMod p) Es) * rename x (C w * mon (K := ZMod p) R) *
      rename x (acc * diffY (p := p) {c}) =
      rename x (mon (K := ZMod p) Es * (C w * mon R) * (acc * diffY (p := p) {c})) := by
    simp only [map_mul]
  rw [e1, ev_rebuild S x, htab, ← ev_rebuild S x, ← e2]
  exact key

/-- A success leaf's kill: against every `P'` that the winner's hit condition kills. -/
def SuccKill (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (v : Alg (ZMod p) m n)
    (Es : Finset (E m n)) (k e : ℕ) (Cs : Finset (E m n)) (acc : Poly p (E m n)) : Prop :=
  ∀ (P' : Poly p (E m n)) (dP j : ℕ), P'.totalDegree ≤ dP →
    (∀ M, IsMatching M → table (mon Es * P' * unhit (p := p) Cs) M = 0) →
    2 * (k + 1) + e + dP ≤ j →
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * rename x acc * rename x P')

/-- **Every success leaf carries the per-edge kill for its winner.** -/
theorem succ_kill_K (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {e : ℕ}
    (hK : KillF S x v Eset (globalFamily Eset U k family query sat) (k + 1) e) :
    AtLeaves (TTree.mcut k) (fun l P => anySuccess (p := p) l = 0 ∨
      ∃ J ∈ family, enU (p := p) U J = 1 ∧ SuccKill S x v Eset k e J.C P)
      (1 : Poly p (E m n)) (root Eset U k family query sat) := by
  have hall := AtLeaves.and (TTree.mcut k) _
    (AtLeaves.and (TTree.mcut k) _ (root_labels (p := p) Eset U k family query sat)
      (root_inv2 (p := p) Eset U k family query sat))
    (AtLeaves.and (TTree.mcut k) _ (root_leaves_family (p := p) Eset U k family query sat)
      (root_deg (p := p) k Eset U family query sat))
  refine AtLeaves.mono _ (fun l P h => ?_) _ _ hall
  obtain ⟨⟨hlab, hinv⟩, hfam, hdeg⟩ := h
  obtain ⟨o, st⟩ := l
  cases o with
  | success j =>
    right
    obtain ⟨J, hJ, hdec, hcov, -⟩ := hlab.1 j rfl
    have hCB : J.C ⊆ st.B := fun c hc =>
      (mem_union.1 (hcov c hc)).resolve_left (Finset.disjoint_left.1 hdec.1.2.2 hc)
    exact ⟨J, List.mem_of_getElem? hJ, enU_of_decided hdec, fun P' dP j' hP' hf fit =>
      pair_kill hx hinv.1.1 hinv.1.2.1 hCB (fun c hc => hinv.1.2.2 c (hCB hc)) hdeg
        (hK.mono hfam le_rfl) hP' hf fit⟩
  | _ => left; simp [anySuccess]

/-- A success leaf's kill against the failure leaves of any tree whose family holds the winner. -/
theorem fail_pair (Eset U : Finset (E m n)) (hU : U ⊆ Eset) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {J : Term m n} (hJ : J ∈ family)
    (hen : enU (p := p) U J = 1) {e j : ℕ} {acc : Poly p (E m n)}
    (hs : SuccKill S x v Eset k e J.C acc) (fit : 2 * (k + 1) + e + k ≤ j) :
    AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v j (rename x (mon (K := ZMod p) Eset) * rename x acc * rename x P'))
      1 (root Eset U k family query sat) := by
  refine AtLeaves.mono _ (fun l P' h => ?_) _ _ (AtLeaves.and (TTree.mcut k) _
    (root_failure_exact (p := p) hU k family query sat)
    (root_deg (p := p) k Eset U family query sat))
  by_cases hf : l.1 = .failure
  · right
    refine hs P' k j h.2 (fun M hM => ?_) fit
    have := h.1 hf J hJ M hM
    simpa only [hen, C_1, one_mul] using this
  · left
    obtain ⟨o, st⟩ := l
    cases o <;> simp_all [isFailure, failW]

/-- `fail_pair` with the failure tree on a smaller seed `Vs ⊆ T` (success tree on `T`). -/
theorem fail_pair_down {Vs T U : Finset (E m n)} (hUV : U ⊆ Vs) (hVT : Vs ⊆ T) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {J : Term m n} (hJ : J ∈ family)
    (hen : enU (p := p) U J = 1) {e j : ℕ} {acc : Poly p (E m n)}
    (hs : SuccKill S x v T k e J.C acc) (fit : 2 * (k + 1) + e + k ≤ j) :
    AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v j (rename x (mon (K := ZMod p) T) * rename x acc * rename x P'))
      1 (root Vs U k family query sat) := by
  refine AtLeaves.mono _ (fun l P' h => ?_) _ _ (AtLeaves.and (TTree.mcut k) _
    (root_failure_exact (p := p) hUV k family query sat)
    (root_deg (p := p) k Vs U family query sat))
  by_cases hf : l.1 = .failure
  · right
    refine hs P' k j h.2 (fun M hM => ?_) fit
    have := h.1 hf J hJ M hM
    rw [mon_sdiff (p := p) hVT]
    have e : mon (K := ZMod p) (T \ Vs) * mon Vs * P' * unhit (p := p) J.C =
        mon (K := ZMod p) (T \ Vs) * (mon Vs * P' * (C (enU (p := p) U J) * unhit J.C)) := by
      rw [hen, C_1]; ring
    rw [e, table_mul, this, mul_zero]
  · left
    obtain ⟨o, st⟩ := l
    cases o <;> simp_all [isFailure, failW]

/-- `fail_pair` with the success tree on the smaller seed `Vs ⊆ T` (failure tree on `T`). -/
theorem fail_pair_up {Vs T U : Finset (E m n)} (hUT : U ⊆ T) (hVT : Vs ⊆ T) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {J : Term m n} (hJ : J ∈ family)
    (hen : enU (p := p) U J = 1) {e j : ℕ} {acc : Poly p (E m n)}
    (hs : SuccKill S x v Vs k e J.C acc) (fit : 2 * (k + 1) + e + (T.card + k) ≤ j) :
    AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
      ZeroAt S v j (rename x (mon (K := ZMod p) T) * rename x acc * rename x P'))
      1 (root T U k family query sat) := by
  refine AtLeaves.mono _ (fun l P' h => ?_) _ _ (AtLeaves.and (TTree.mcut k) _
    (root_failure_exact (p := p) hUT k family query sat)
    (root_deg (p := p) k T U family query sat))
  by_cases hf : l.1 = .failure
  · right
    have hdeg : (mon (K := ZMod p) (T \ Vs) * P').totalDegree ≤ T.card + k :=
      (totalDegree_mul _ _).trans (Nat.add_le_add ((mon_degree _).trans
        (card_le_card sdiff_subset)) h.2)
    have h1 := hs (mon (K := ZMod p) (T \ Vs) * P') (T.card + k) j hdeg (fun M hM => by
      have := h.1 hf J hJ M hM
      rw [mon_sdiff (p := p) hVT, hen, C_1, one_mul] at this
      rw [← this]; congr 1; ring) fit
    rw [mon_sdiff (p := p) hVT]
    convert h1 using 1
    simp only [map_mul]; ring
  · left
    obtain ⟨o, st⟩ := l
    cases o <;> simp_all [isFailure, failW]

/-! ### Tree algebra from leaf-pair kills -/

section Alg
variable {α : Type} (q : Poly p (E m n) → Poly p (E m n)) (x)

/-- **Cross kill from leaf pairs.** -/
theorem cross_kill_P {z : Poly p σ} {b : ℕ} (sw fw : α → ZMod p) (tX tY : TTree m n α)
    (hX : AtLeaves q (fun l P => sw l = 0 ∨ AtLeaves q (fun b' P' => fw b' = 0 ∨
      ZeroAt S v b (z * rename x P * rename x P')) 1 tY) 1 tX) :
    ZeroAt S v b (z * rename x (wlsum q sw 1 tX) * rename x (wlsum q fw 1 tY)) := by
  have h := wlsum_zeroAt (S := S) (v := v) (f := z * rename x (wlsum q fw 1 tY)) (j := b) q x sw
    tX 1 (AtLeaves.mono q (fun l P h => ?_) _ _ hX)
  · convert h using 1; ring
  rcases h with h0 | hY
  · exact Or.inl h0
  · right
    have := wlsum_zeroAt (S := S) (v := v) (f := z * rename x P) (j := b) q x fw tY 1 hY
    convert this using 1; ring

/-- **Triple kill from leaf pairs.** -/
theorem triple_kill_P {z : Poly p σ} {b D : ℕ} (sw fw : α → ZMod p) (tU tF tG : TTree m n α)
    (hU : AtLeaves q (fun l P => sw l = 0 ∨
      (AtLeaves q (fun b' P' => fw b' = 0 ∨ ZeroAt S v b (z * rename x P * rename x P')) 1 tF ∨
       AtLeaves q (fun b' P' => fw b' = 0 ∨ ZeroAt S v b (z * rename x P * rename x P')) 1 tG))
      1 tU)
    (dF : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tF)
    (dG : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tG) :
    ZeroAt S v (b + D) (z * rename x (wlsum q sw 1 tU) * rename x (wlsum q fw 1 tF) *
      rename x (wlsum q fw 1 tG)) := by
  have h := wlsum_zeroAt (S := S) (v := v)
    (f := z * (rename x (wlsum q fw 1 tF) * rename x (wlsum q fw 1 tG)))
    (j := b + D) q x sw tU 1 (AtLeaves.mono q (fun l P h => ?_) _ _ hU)
  · convert h using 1; ring
  rcases h with h0 | hF | hG
  · exact Or.inl h0
  · right
    have k := (wlsum_zeroAt (S := S) (v := v) (f := z * rename x P) (j := b) q x fw tF 1 hF).right
      (wlsum_degree q x fw tG dG) le_rfl
    convert k using 1; ring
  · right
    have k := (wlsum_zeroAt (S := S) (v := v) (f := z * rename x P) (j := b) q x fw tG 1 hG).right
      (wlsum_degree q x fw tF dF) le_rfl
    convert k using 1; ring

/-- **The tree union identity from leaf-pair kills** (no certificate). -/
theorem tree_union_P {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (tU tF tG : TTree m n α)
    (dU : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tU)
    (dF : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tF)
    (dG : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 tG)
    (pU : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tU) - rename x (wlsum q fw 1 tU))))
    (pF : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tF) - rename x (wlsum q fw 1 tF))))
    (pG : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 tG) - rename x (wlsum q fw 1 tG))))
    (sF : AtLeaves q (fun l P => sw l = 0 ∨ AtLeaves q (fun b' P' => fw b' = 0 ∨
      ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 tU) 1 tF)
    (sG : AtLeaves q (fun l P => sw l = 0 ∨ AtLeaves q (fun b' P' => fw b' = 0 ∨
      ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 tU) 1 tG)
    (sU : AtLeaves q (fun l P => sw l = 0 ∨
      (AtLeaves q (fun b' P' => fw b' = 0 ∨
        ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 tF ∨
       AtLeaves q (fun b' P' => fw b' = 0 ∨
        ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 tG)) 1 tU) :
    ZeroAt S v (a + 2 * D) (z * (rename x (wlsum q sw 1 tU) -
      (rename x (wlsum q sw 1 tF) + rename x (wlsum q sw 1 tG) -
        rename x (wlsum q sw 1 tF) * rename x (wlsum q sw 1 tG)))) := by
  have cF := cross_kill_P (S := S) (v := v) (z := z) (b := a + D) x q sw fw tF tU sF
  have cG := cross_kill_P (S := S) (v := v) (z := z) (b := a + D) x q sw fw tG tU sG
  have cU := triple_kill_P (S := S) (v := v) (z := z) (b := a + D) (D := D) x q sw fw tU tF tG
    sU dF dG
  rw [show a + D + D = a + 2 * D by omega] at cU
  exact union_alg (wlsum_degree q x sw tU dU) (wlsum_degree q x fw tU dU)
    (wlsum_degree q x sw tF dF) (wlsum_degree q x fw tF dF)
    (wlsum_degree q x sw tG dG) (wlsum_degree q x fw tG dG) pU pF pG cF cG cU

/-- **Equal outputs from leaf-pair kills** (no certificate). -/
theorem tree_eq_P {z : Poly p σ} {a D : ℕ} (sw fw : α → ZMod p) (t₁ t₂ : TTree m n α)
    (d₁ : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 t₁)
    (d₂ : AtLeaves q (fun _ P => (rename x P).totalDegree ≤ D) 1 t₂)
    (p₁ : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 t₁) - rename x (wlsum q fw 1 t₁))))
    (p₂ : ZeroAt S v a (z * (1 - rename x (wlsum q sw 1 t₂) - rename x (wlsum q fw 1 t₂))))
    (s₁ : AtLeaves q (fun l P => sw l = 0 ∨ AtLeaves q (fun b' P' => fw b' = 0 ∨
      ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 t₂) 1 t₁)
    (s₂ : AtLeaves q (fun l P => sw l = 0 ∨ AtLeaves q (fun b' P' => fw b' = 0 ∨
      ZeroAt S v (a + D) (z * rename x P * rename x P')) 1 t₁) 1 t₂) :
    ZeroAt S v (a + D) (z * (rename x (wlsum q sw 1 t₁) - rename x (wlsum q sw 1 t₂))) := by
  have c₁ := cross_kill_P (S := S) (v := v) (z := z) (b := a + D) x q sw fw t₁ t₂ s₁
  have c₂ := cross_kill_P (S := S) (v := v) (z := z) (b := a + D) x q sw fw t₂ t₁ s₂
  exact eq_alg (wlsum_degree q x sw t₁ d₁) (wlsum_degree q x sw t₂ d₂) p₁ p₂ c₁ c₂

end Alg

/-! ### The stage laws with per-edge kills -/

/-- Success leaves against the failure leaves of a tree on the same seed. -/
theorem succ_pair (hx : EdgeMap S x) {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (F G : List (Term m n)) (hFG : ∀ J ∈ F, J ∈ G)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {e j : ℕ} (hK : KillF S x v Eset (globalFamily Eset U k F query sat) (k + 1) e)
    (fit : 2 * (k + 1) + e + k ≤ j) :
    AtLeaves (TTree.mcut k) (fun l P => anySuccess (p := p) l = 0 ∨
      AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
        ZeroAt S v j (rename x (mon (K := ZMod p) Eset) * rename x P * rename x P'))
        1 (root Eset U k G query sat))
      1 (root Eset U k F query sat) :=
  AtLeaves.mono _ (fun _ _ h => h.imp_right fun ⟨J, hJ, hen, hs⟩ =>
    fail_pair Eset U hU k G query sat (hFG J hJ) hen hs fit) _ _
    (succ_kill_K hx Eset U k F query sat hK)

/-- **Tree union, per-edge form**: no `|C(J)|` bound. -/
theorem stage_union_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (F G : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Dc e a H : ℕ} (hEe : Eset.card ≤ e)
    (hDH : k + H ≤ Dc)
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
  have fit : 2 * (k + 1) + e + k ≤ a + k := by omega
  have hc1 : k + 1 ≤ Dc := by omega
  refine tree_union_P x (TTree.mcut k) anySuccess isFailure _ _ _
    (root_deg_rename Eset U k _ query sat) (root_deg_rename Eset U k _ query sat)
    (root_deg_rename Eset U k _ query sat) (part _ hFU) (part _ hFF) (part _ hFG) ?_ ?_ ?_
  · exact succ_pair hx hU k F (F ++ G) (fun J hJ => List.mem_append_left _ hJ) query sat
      (hFF.mono subset_rfl hc1) fit
  · exact succ_pair hx hU k G (F ++ G) (fun J hJ => List.mem_append_right _ hJ) query sat
      (hFG.mono subset_rfl hc1) fit
  · refine AtLeaves.mono _ (fun _ _ h => h.imp_right fun ⟨J, hJ, hen, hs⟩ => ?_) _ _
      (succ_kill_K hx Eset U k (F ++ G) query sat (hFU.mono subset_rfl hc1))
    rcases List.mem_append.mp hJ with h | h
    · exact Or.inl (fail_pair Eset U hU k F query sat h hen hs fit)
    · exact Or.inr (fail_pair Eset U hU k G query sat h hen hs fit)

/-- **Seed change, per-edge form**: for `U ⊆ V ⊆ T`. -/
theorem stage_seed_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {U Vs T : Finset (E m n)} (hUV : U ⊆ Vs) (hVT : Vs ⊆ T) (k : ℕ)
    (F : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Dc e a H : ℕ} (hTe : T.card ≤ e)
    (hDH : k + H ≤ Dc)
    (h1 : 1 ≤ H) (hE : T.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hFV : KillF S x v Vs (globalFamily Vs U k F query sat) Dc e)
    (hFT : KillF S x v T (globalFamily T U k F query sat) Dc e) :
    ZeroAt S v (a + T.card + k) (rename x (mon T) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Vs U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root T U k F query sat)))) := by
  have hEV : Vs.card ≤ H := (card_le_card hVT).trans hE
  have hVe : Vs.card ≤ e := (card_le_card hVT).trans hTe
  have hc1 : k + 1 ≤ Dc := by omega
  refine tree_eq_P x (TTree.mcut k) anySuccess isFailure _ _
    (root_deg_rename Vs U k F query sat) (root_deg_rename T U k F query sat)
    (lift_seed (x := x) hVT
      (part_K hx Bd hv Vs U k F query sat hVe h1 hEV hsat hquery hDH fitH hFV))
    ((part_K hx Bd hv T U k F query sat hTe h1 hE hsat hquery hDH fitH hFT).up (by omega)) ?_ ?_
  · exact AtLeaves.mono _ (fun _ _ h => h.imp_right fun ⟨J, hJ, hen, hs⟩ =>
      fail_pair_up (hUV.trans hVT) hVT k F query sat hJ hen hs (by omega)) _ _
      (succ_kill_K hx Vs U k F query sat (hFV.mono subset_rfl hc1))
  · exact AtLeaves.mono _ (fun _ _ h => h.imp_right fun ⟨J, hJ, hen, hs⟩ =>
      fail_pair_down hUV hVT k F query sat hJ hen hs (by omega)) _ _
      (succ_kill_K hx T U k F query sat (hFT.mono subset_rfl hc1))

/-- **Idempotence, per-edge form.** -/
theorem stage_idem_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {Dc e a H : ℕ} (hEe : Eset.card ≤ e) (hDH : k + H ≤ Dc)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hF : KillF S x v Eset (globalFamily Eset U k F query sat) Dc e) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)))) := by
  set t := root Eset U k F query sat
  have part := part_K hx Bd hv Eset U k F query sat hEe h1 hE hsat hquery hDH fitH hF
  have cr := cross_kill_P x (TTree.mcut k) (anySuccess (p := p)) isFailure t t
    (succ_pair hx hU k F F (fun _ h => h) query sat (hF.mono subset_rfl (by omega))
      (show 2 * (k + 1) + e + k ≤ a + k by omega))
  have ds := wlsum_degree (TTree.mcut k) x (anySuccess (p := p)) t
    (root_deg_rename Eset U k F query sat)
  have t1 := part.left (y := rename x (wlsum (TTree.mcut k) anySuccess 1 t)) ds le_rfl
  have h0 := (ZeroAt.cube (p := p) (by simp) : ZeroAt S v (a + k) (0 : Poly p σ)).sub (t1.add cr)
  convert h0 using 1
  ring

/-- **Same members, same output, per-edge form.** -/
theorem stage_same_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ) (F₁ F₂ : List (Term m n))
    (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {Dc e a H : ℕ} (hEe : Eset.card ≤ e) (hDH : k + H ≤ Dc)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + e ≤ a)
    (hF₁ : KillF S x v Eset (globalFamily Eset U k F₁ query sat) Dc e)
    (hF₂ : KillF S x v Eset (globalFamily Eset U k F₂ query sat) Dc e) :
    ZeroAt S v (a + k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₁ query sat)) -
        rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F₂ query sat)))) := by
  have part := fun fam (h : KillF S x v Eset (globalFamily Eset U k fam query sat) Dc e) =>
    part_K hx Bd hv Eset U k fam query sat hEe h1 hE hsat hquery hDH fitH h
  have fit : 2 * (k + 1) + e + k ≤ a + k := by omega
  exact tree_eq_P x (TTree.mcut k) anySuccess isFailure _ _
    (root_deg_rename Eset U k F₁ query sat) (root_deg_rename Eset U k F₂ query sat)
    (part F₁ hF₁) (part F₂ hF₂)
    (succ_pair hx hU k F₁ F₂ h12 query sat (hF₁.mono subset_rfl (by omega)) fit)
    (succ_pair hx hU k F₂ F₁ h21 query sat (hF₂.mono subset_rfl (by omega)) fit)

end TheoremP.Mobius.Leaves
