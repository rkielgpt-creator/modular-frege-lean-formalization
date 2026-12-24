module

public import TheoremP.D9GateP
public import TheoremP.D9Single

@[expose] public section

/-!
# The child law on literals: `Y_J ≡ D_J·ℓ_J` and the bottom OR, with no `|C(J)|`

Prior art checked (22 Dec, 22:55 UTC): `D9Single.single_H2` links the seeded singleton sum to
`allowedProd · ∏_{c ∈ C}(1 − X_c)` (fits carry `|C|`); `D9OddGate.odd_gate_term` then needs
`hBt : termPoly J ≡ B_i`.  `D9Bottom.Board.bottom_mixed` already has the bottom law from
`Y ≡ D·ℓ`, the per-edge diffuse kills and the absorption `lℓ`, all as hypotheses; nothing
supplied `ℓ` as a tree.  MixedTransfer (bottom literals): `ℓ_i` is "the individual success sum
with empty seed for the diffuse part alone", and that singleton is one of the families.

* `diffTerm J = ⟨∅, J.A, J.C⟩`, `ellJ` its success sum at seed `∅` (the `ℓ_J`).
* `link_EU`: `X_E(f_{[J]}(E, U) − en_U(J)·ℓ_J) ≡ 0`, a tree equality by leaf-pair kills
  (`D9PerEdge`); `single_link_P`: summed, `Σ_E X_E Σ_U ± f − D_J·ℓ_J ≡ 0` at `2(k + H) + 3k`.
* `ell_kill`: `ℓ_J·X_c ≡ 0` at `2k + 3` for `c ∈ C(J)`; `fail_zkill`, `ell_absorb`: a multiplier
  killing every literal fixes `ℓ_J`.
* `bottom_lit`: the bottom OR's join law for `1 − gP[J]^{p−1}` (via `Board.bottom_mixed`).
* `OddFamL`: `OddFam` plus the diffuse-alone singletons (lead, 22:54 UTC; `|I| ≤ 5m + 2`).
* `odd_gate_lit`: the odd side with `B_i = gP[J_i]^{p−1}` (no `hB`, `hsingle`, `hBt`), and
  `odd_gate_params_lit` at `H = 2k`, `a = 10k`, `L = 16k`: budget `8k(p + 7)`.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- The diffuse part alone, with no dense requirement. -/
def diffTerm (J : Term m n) : Term m n := ⟨∅, J.A, J.C⟩

/-- `ℓ_J`: the diffuse-alone success sum at the empty seed. -/
def ellJ (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (J : Term m n) : Poly p (E m n) :=
  wlsum (TTree.mcut k) anySuccess 1 (root ∅ ∅ k [diffTerm J] query sat)

lemma enU_diffTerm (U : Finset (E m n)) (J : Term m n) : enU (p := p) U (diffTerm J) = 1 := by
  simp [enU, diffTerm]

lemma mon_empty' : (mon (K := ZMod p) (∅ : Finset (E m n)) : Poly p (E m n)) = 1 := by
  simp [mon]

/-- **A multiplier killing every edge of `C` kills every failure leaf** (expand in matching
monomials; each contains a hit). -/
theorem fail_zkill (hx : EdgeMap S x) {Cs : Finset (E m n)} {z : Poly p σ} {r' dP : ℕ}
    {P' : Poly p (E m n)} (hP' : P'.totalDegree ≤ dP)
    (hf : ∀ M, IsMatching M → table (P' * unhit (p := p) Cs) M = 0)
    (hz : ∀ c ∈ Cs, ZeroAt S v r' (z * X (x c))) :
    ZeroAt S v (r' + dP) (z * rename x P') := by
  suffices h : ZeroAt S v (r' + dP) (z * rename x (rebuild (table P'))) by
    unfold ZeroAt at h ⊢
    rwa [map_mul, ← ev_rebuild S x, ← map_mul] at h
  rw [rebuild, map_sum, mul_sum]
  refine ZeroAt.sum fun T _ => ?_
  by_cases hm : IsMatching T
  swap
  · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]
  by_cases hw' : wt (table P') T = 0
  · simp [hw', ZeroAt]
  obtain ⟨V, hVT, hV⟩ := wt_witness hw'
  have hu : table (unhit (p := p) Cs) V = 0 := by
    have := hf V (hm.mono hVT)
    rw [table_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hV
  obtain ⟨c, hcC, hcV⟩ : ∃ c ∈ Cs, c ∈ V := by
    rw [table_unhit, prod_eq_zero_iff] at hu
    obtain ⟨c, hc, h0⟩ := hu
    refine ⟨c, hc, ?_⟩
    by_contra h; simp [h] at h0
  have hcT := hVT hcV
  have hT : T.card ≤ dP := by by_contra h; exact hw' (wt_degree (by omega))
  have hdeg : (C (wt (table P') T) * rename x (mon (K := ZMod p) (T.erase c))).totalDegree ≤ dP :=
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      refine (totalDegree_rename_le _ _).trans ((mon_degree _).trans ?_)
      rw [card_erase_of_mem hcT]; omega)
  have h := (hz c hcC).right hdeg le_rfl
  have hmon : (mon (K := ZMod p) T : Poly p (E m n)) = X c * mon (T.erase c) := by
    unfold mon; rw [mul_prod_erase _ _ hcT]
  convert h using 1
  rw [hmon]
  simp only [map_mul, rename_X, rename_C]
  ring

/-- **The per-seed link**: `X_E (f_{[J]}(E, U) − en_U(J) ℓ_J) ≡ 0`. -/
theorem link_EU (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {E' U : Finset (E m n)} (hU : U ⊆ E') (kt : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {e a H : ℕ} (hEe : E'.card ≤ e) (h1 : 1 ≤ H) (hE : E'.card ≤ H)
    (hsat : ∀ st, (sat st).length ≤ H) (hquery : ∀ st J, (query st J).length ≤ H)
    (fitH : 2 * (kt + H) + e ≤ a)
    (hK1 : KillF S x v E' (globalFamily E' U kt [J] query sat) (kt + H) e)
    (hK0 : KillF S x v ∅ (globalFamily ∅ ∅ kt [diffTerm J] query sat) (kt + H) 0) :
    ZeroAt S v (a + kt) (rename x (mon (K := ZMod p) E') *
      (rename x (fOut (p := p) E' U kt [J] query sat 0) -
        C (enU (p := p) U J) * rename x (ellJ (p := p) kt query sat J))) := by
  rw [singleton_weights]
  have hD1 : kt + 1 ≤ kt + H := by omega
  by_cases hen : enU (p := p) U J = 1
  · rw [hen, C_1, one_mul, ellJ]
    have p₁ := part_K hx Bd hv E' U kt [J] query sat hEe h1 hE hsat hquery le_rfl fitH hK1
    have p₀ := part_K hx Bd hv ∅ ∅ kt [diffTerm J] query sat (by simp) h1 (by simp) hsat hquery
      le_rfl (show 2 * (kt + H) + 0 ≤ 2 * (kt + H) by omega) hK0
    have p₂ := p₀.left (y := rename x (mon (K := ZMod p) E'))
      ((totalDegree_rename_le _ _).trans (mon_degree _)) (show 2 * (kt + H) + E'.card ≤ a by omega)
    simp only [mon_empty', map_one, one_mul] at p₂
    refine tree_eq_P x (TTree.mcut kt) anySuccess isFailure _ _
      (root_deg_rename E' U kt [J] query sat) (root_deg_rename ∅ ∅ kt [diffTerm J] query sat)
      p₁ p₂ ?_ ?_
    · refine AtLeaves.mono _ (fun l P h => ?_) _ _
        (succ_kill_K hx E' U kt [J] query sat (hK1.mono subset_rfl hD1))
      rcases h with h | ⟨J', hJ', -, hs⟩
      · exact Or.inl h
      right
      rw [List.mem_singleton.mp hJ'] at hs
      refine AtLeaves.mono _ (fun l' P' h' => ?_) _ _ (AtLeaves.and (TTree.mcut kt) _
        (root_failure_exact (p := p) (subset_refl (∅ : Finset (E m n))) kt [diffTerm J] query sat)
        (root_deg (p := p) kt ∅ ∅ [diffTerm J] query sat))
      by_cases hf : l'.1 = .failure
      · right
        refine hs P' kt (a + kt) h'.2 (fun M hM => ?_) (by omega)
        have h0 := h'.1 hf (diffTerm J) (List.mem_singleton_self _) M hM
        simp only [enU_diffTerm, C_1, one_mul, mon_empty'] at h0
        rw [mul_assoc, table_mul]
        exact mul_eq_zero_of_right _ h0
      · left
        obtain ⟨o, st⟩ := l'
        cases o <;> simp_all [isFailure, failW]
    · refine AtLeaves.mono _ (fun l P h => ?_) _ _
        (succ_kill_K hx ∅ ∅ kt [diffTerm J] query sat (hK0.mono subset_rfl hD1))
      rcases h with h | ⟨J', hJ', -, hs⟩
      · exact Or.inl h
      right
      rw [List.mem_singleton.mp hJ'] at hs
      refine AtLeaves.mono _ (fun l' P' h' => ?_) _ _ (AtLeaves.and (TTree.mcut kt) _
        (root_failure_exact (p := p) hU kt [J] query sat)
        (root_deg (p := p) kt E' U [J] query sat))
      by_cases hf : l'.1 = .failure
      · right
        have hdeg : (mon (K := ZMod p) E' * P').totalDegree ≤ E'.card + kt :=
          (totalDegree_mul _ _).trans (Nat.add_le_add (mon_degree _) h'.2)
        have h0 := h'.1 hf J (List.mem_singleton_self _)
        have := hs (mon (K := ZMod p) E' * P') (E'.card + kt) (a + kt) hdeg (fun M hM => by
          have h2 := h0 M hM
          rw [hen, C_1, one_mul] at h2
          rw [mon_empty', one_mul]; exact h2) (by omega)
        rw [mon_empty', map_one, one_mul] at this
        convert this using 1
        simp only [map_mul]; ring
      · left
        obtain ⟨o, st⟩ := l'
        cases o <;> simp_all [isFailure, failW]
  · have h0 : enU (p := p) U J = 0 := by
      unfold enU at hen ⊢; split_ifs at hen ⊢ <;> simp_all
    rw [h0, C_0, zero_mul, sub_zero]
    have hw : wlsum (TTree.mcut kt) anySuccess (p := p) 1 (root E' U kt [J] query sat) = 0 := by
      rw [wlsum_congr (p := p) (w' := fun _ => (0 : ZMod p)) _ ?_, wlsum_zero (TTree.mcut kt)]
      refine AtLeaves.mono _ (fun l _ h => ?_) _ _ (root_labels (p := p) E' U kt [J] query sat)
      obtain ⟨o, st⟩ := l
      cases o with
      | success j =>
        obtain ⟨J', hJ', hdec, -⟩ := h.1 j rfl
        have he := enU_of_decided (p := p) hdec
        have hJJ : J' = J := by simpa using List.mem_of_getElem? hJ'
        rw [hJJ] at he; exact absurd he hen
      | _ => simp [anySuccess]
    rw [hw, map_zero, mul_zero]
    simp [ZeroAt]

/-- **The singleton link, literal form**: the seeded singleton sum is `D_J · ℓ_J`. -/
theorem single_link_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (J : Term m n)
    {k : ℕ} (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {H : ℕ} (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H)
    (hF : H2mid S x v k query sat [J] H) (hF0 : H2mid S x v k query sat [diffTerm J] H) :
    ZeroAt S v (2 * (k + H) + 3 * k)
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (ellJ (p := p) k query sat J)) := by
  refine out_sum_single hx J hk hA k query sat (fun E' hm hc U hU => ?_)
  have hs : E' ∈ small (m := m) (n := n) k := by
    simp only [small, mem_filter, mem_univ, true_and]; exact ⟨hm, hc⟩
  have h0 : (∅ : Finset (E m n)) ∈ small (m := m) (n := n) k := by
    simp only [small, mem_filter, mem_univ, true_and]
    exact ⟨hm.mono (empty_subset _), by simp; omega⟩
  have hK0 := hF0 ∅ (small_mid k h0) ∅ subset_rfl
  rw [card_empty, mul_zero] at hK0
  have := link_EU (a := 2 * (k + H) + 2 * k) (e := 2 * E'.card) hx Bd hv hU k J query sat
    (by omega) h1 (by omega) hsat hquery (by omega) (hF E' (small_mid k hs) U hU) hK0
  rw [show 2 * (k + H) + 2 * k + k = 2 * (k + H) + 3 * k by omega] at this
  exact this

/-- **Per-edge diffuse kill**: `ℓ_J · X_c ≡ 0` for `c ∈ C(J)`. -/
theorem ell_kill (hx : EdgeMap S x) (kt : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {H : ℕ} (h1 : 1 ≤ H)
    (hK0 : KillF S x v ∅ (globalFamily ∅ ∅ kt [diffTerm J] query sat) (kt + H) 0)
    {c : E m n} (hc : c ∈ J.C) :
    ZeroAt S v (2 * (kt + 1) + 1) (rename x (ellJ (p := p) kt query sat J) * X (x c)) := by
  have hcond : ∀ M : Finset (E m n), IsMatching M →
      table (mon (K := ZMod p) ∅ * X c * unhit (p := p) (diffTerm J).C) M = 0 := by
    intro M _
    rw [mon_empty', one_mul, table_mul, table_unhit,
      ← mul_prod_erase _ _ (show c ∈ (diffTerm J).C from hc)]
    by_cases hcM : c ∈ M <;> simp [table, point, hcM]
  have h := wlsum_zeroAt (S := S) (v := v) (f := X (x c)) (j := 2 * (kt + 1) + 1) (TTree.mcut kt)
    x anySuccess (root ∅ ∅ kt [diffTerm J] query sat) 1 (AtLeaves.mono _ (fun l P h => ?_) _ _
      (succ_kill_K hx ∅ ∅ kt [diffTerm J] query sat (hK0.mono subset_rfl (by omega))))
  · rw [ellJ]; rw [mul_comm (X (x c))] at h; exact h
  rcases h with h | ⟨J', hJ', -, hs⟩
  · exact Or.inl h
  right
  rw [List.mem_singleton.mp hJ'] at hs
  have := hs (X c) 1 _ (totalDegree_X _).le hcond le_rfl
  rw [mon_empty', map_one, one_mul, rename_X] at this
  convert this using 1; ring

/-- **Diffuse absorption**: a multiplier killing every literal fixes `ℓ_J`. -/
theorem ell_absorb (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (kt : ℕ)
    (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {H : ℕ} (h1 : 1 ≤ H)
    (hsat : ∀ st, (sat st).length ≤ H) (hquery : ∀ st J, (query st J).length ≤ H)
    (hK0 : KillF S x v ∅ (globalFamily ∅ ∅ kt [diffTerm J] query sat) (kt + H) 0)
    {ι : Type} {I : Finset ι} {u : ι → Poly p σ} {T : ι → Finset (E m n)}
    (hl : ∀ i ∈ I, Literal S x (u i) (T i)) (coverC : ∀ c ∈ J.C, ∃ i ∈ I, c ∈ T i) :
    ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt S v r (z * u j)) →
      ZeroAt S v (r + 2 * (kt + H)) (z * rename x (ellJ (p := p) kt query sat J) - z) := by
  intro r z hz h
  have hzc : ∀ c ∈ (diffTerm J).C, ZeroAt S v (r + 1) (z * X (x c)) := fun c hc => by
    obtain ⟨i, hi, hci⟩ := coverC c hc
    exact (hl i hi).lower hx hci (h i hi)
  have p₀ := part_K hx Bd hv ∅ ∅ kt [diffTerm J] query sat (by simp) h1 (by simp) hsat hquery
    le_rfl (show 2 * (kt + H) + 0 ≤ 2 * (kt + H) by omega) hK0
  simp only [mon_empty', map_one, one_mul] at p₀
  have t1 := p₀.left (y := z) hz (show 2 * (kt + H) + r ≤ r + 2 * (kt + H) by omega)
  have tf := wlsum_zeroAt (S := S) (v := v) (f := z) (j := r + 1 + kt) (TTree.mcut kt) x isFailure
    (root ∅ ∅ kt [diffTerm J] query sat) 1 (AtLeaves.mono _ (fun l P' h' => ?_) _ _
      (AtLeaves.and (TTree.mcut kt) _
        (root_failure_exact (p := p) (subset_refl (∅ : Finset (E m n))) kt [diffTerm J] query sat)
        (root_deg (p := p) kt ∅ ∅ [diffTerm J] query sat)))
  · have := (ZeroAt.cube (p := p) (by simp) : ZeroAt S v (r + 2 * (kt + H)) (0 : Poly p σ)).sub
      (t1.add (tf.up (by omega)))
    convert this using 1
    rw [ellJ]; ring
  by_cases hf : l.1 = .failure
  · right
    exact fail_zkill hx h'.2 (fun M hM => by
      have h0 := h'.1 hf (diffTerm J) (List.mem_singleton_self _) M hM
      simp only [enU_diffTerm, C_1, one_mul, mon_empty'] at h0
      exact h0) hzc
  · left
    obtain ⟨o, st⟩ := l
    cases o <;> simp_all [isFailure, failW]

/-- **The bottom OR on literals**: the join law for `1 − gP[J]^{p−1}`, with `D_J`, `ℓ_J`. -/
theorem bottom_lit (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {H Δ : ℕ} (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H)
    (hF : H2mid S x v k query sat [J] H) (hF0 : H2mid S x v k query sat [diffTerm J] H)
    {ι : Type} {I : Finset ι} {u : ι → Poly p σ} {T : ι → Finset (E m n)}
    (hl : ∀ i ∈ I, Literal S x (u i) (T i))
    (edges : ∀ i ∈ I, ∀ e ∈ T i, (∃ w ∈ J.H, e ∈ edgesAt w \ J.A w) ∨ e ∈ J.C)
    (cover : ∀ w ∈ J.H, ∀ e ∈ edgesAt w \ J.A w, ∃ i ∈ I, e ∈ T i)
    (coverC : ∀ c ∈ J.C, ∃ i ∈ I, c ∈ T i)
    (hΔ : 2 * (k + H) + 10 * k + (p - 1) * (2 * k) ≤ Δ) :
    JoinLaw S Δ I u (1 - gP (p := p) k query sat x [J] ^ (p - 1)) v := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hm : (p - 2) * (2 * k) ≤ (p - 1) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
  have h0 : (∅ : Finset (E m n)) ∈ mid (m := m) (n := n) k := small_mid k (by
    simp only [small, mem_filter, mem_univ, true_and]
    exact ⟨fun e he => absurd he (notMem_empty e), by simp; omega⟩)
  have hK0 := hF0 ∅ h0 ∅ subset_rfl
  rw [card_empty, mul_zero] at hK0
  have idem := gate_idem_mid_P (a := 2 * (k + H) + 4 * k) (L := 2 * (k + H) + 10 * k) hx Bd hv k
    query sat [J] h1 hkH hsat hquery le_rfl (by omega) hF
  have pw := D9.pow_idem _ (gP_degree (p := p) k query sat x [J]) idem le_rfl
  have sg := seed_gate_mid_P (a := 2 * (k + H) + 2 * k) hx Bd hv k J query sat h1 (by omega) hsat
    hquery le_rfl hF
  have sl := single_link_P hx Bd hv J hk hA query sat h1 (by omega) hsat hquery hF hF0
  have hY : ZeroAt S v (2 * (k + H) + 10 * k + (p - 2) * (2 * k))
      (gP (p := p) k query sat x [J] ^ (p - 1) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (ellJ (p := p) k query sat J)) := by
    have := pw.add ((sl.up (by omega)).sub (sg.up (by omega)))
    convert this using 1
    simp only [gP]; ring
  exact Board.bottom_mixed (c := 2 * (k + 1) + 1) (hℓ := 2 * (k + H)) Bd hv hl hA hY
    (pow_degree' _ (gP_degree (p := p) k query sat x [J]) _)
    (fun i hi e he => (edges i hi e he).imp id fun hc => ell_kill hx k J query sat h1 hK0 hc)
    cover (ell_absorb hx Bd hv k J query sat h1 hsat hquery hK0 hl coverC)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The odd side's families with the diffuse-alone singletons (MixedTransfer). -/
def OddFamL (Js fam : List (Term m n)) : Prop :=
  OddFam Js fam ∨ ∃ i, ∃ hi : i < Js.length, fam = [diffTerm Js[i]]

/-- **The odd side with the children's polynomials the singleton gates** `B_i = gP[J_i]^{p−1}`:
no `hB`, `hsingle` or `hBt`; the bottom ORs are `bottom_lit`. -/
theorem odd_gate_lit (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (Js : List (Term m n)) (B : ℕ → Poly p σ)
    (hBd : ∀ i (hi : i < Js.length), B i = gP (p := p) k query sat x [Js[i]] ^ (p - 1))
    {a H L μ' Δ : ℕ} (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L) (hF : ∀ fam, OddFamL Js fam → H2mid S x v k query sat fam H)
    (hμ : (p - 1) * (2 * k) ≤ μ')
    (f1 : L + (p - 2) * (2 * k) + (p - 1) * (2 * k) ≤ 4 * μ') (f3 : 4 * μ' ≤ Δ) :
    JoinLaw S Δ (range Js.length) B (Yp (p := p) k query sat x Js Js.length) v :=
  odd_gate_P (cB := 0) hx Bd hv k query sat Js B h1 hkH hsat hquery fitH hL
    (fun fam hf => hF fam (Or.inl hf))
    (fun i hi => by rw [hBd i hi, sub_self]; simp [ZeroAt]) hμ f1 (by omega) f3

/-- **The odd side on literals at concrete parameters**: `H = 2k`, `a = 10k`, `L = 16k`,
`μ′ = 16k + 2k(p − 1)`; budget `8k(p + 7)`.  Assumes only `1 ≤ k` and saturation and query
lists of length `≤ 2k`; no bound on `|C(J)|`. -/
theorem odd_gate_params_lit (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (hk : 1 ≤ k) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (Js : List (Term m n)) (B : ℕ → Poly p σ)
    (hBd : ∀ i (hi : i < Js.length), B i = gP (p := p) k query sat x [Js[i]] ^ (p - 1))
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    (hF : ∀ fam, OddFamL Js fam → H2mid S x v k query sat fam (2 * k)) :
    JoinLaw S (8 * k * (p + 7)) (range Js.length) B
      (Yp (p := p) k query sat x Js Js.length) v := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have h := odd_gate_lit (a := 10 * k) (H := 2 * k) (L := 16 * k)
    (μ' := 16 * k + (q + 2 - 1) * (2 * k)) (Δ := 8 * k * (q + 2 + 7)) hx Bd hv k query sat Js B
    hBd (by omega) le_rfl hsat hquery (by omega) (by omega) hF (by omega)
    (by simp only [show q + 2 - 2 = q by omega, show q + 2 - 1 = q + 1 by omega]; nlinarith)
    (by simp only [show q + 2 - 1 = q + 1 by omega]; nlinarith)
  exact h

/-- **The bottom OR at the same parameters** (`H = 2k`): budget `2k(p + 7)`. -/
theorem bottom_lit_params (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    (hF : H2mid S x v k query sat [J] (2 * k))
    (hF0 : H2mid S x v k query sat [diffTerm J] (2 * k))
    {ι : Type} {I : Finset ι} {u : ι → Poly p σ} {T : ι → Finset (E m n)}
    (hl : ∀ i ∈ I, Literal S x (u i) (T i))
    (edges : ∀ i ∈ I, ∀ e ∈ T i, (∃ w ∈ J.H, e ∈ edgesAt w \ J.A w) ∨ e ∈ J.C)
    (cover : ∀ w ∈ J.H, ∀ e ∈ edgesAt w \ J.A w, ∃ i ∈ I, e ∈ T i)
    (coverC : ∀ c ∈ J.C, ∃ i ∈ I, c ∈ T i) :
    JoinLaw S (2 * k * (p + 7)) I u (1 - gP (p := p) k query sat x [J] ^ (p - 1)) v := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hk1 : 1 ≤ k := by omega
  refine bottom_lit hx Bd hv k J hk hA query sat (by omega) le_rfl hsat hquery hF hF0 hl edges
    cover coverC ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; nlinarith

end TheoremP.Mobius.Leaves
