module

public import TheoremP.D9SignedCut
public import TheoremP.D9SeedGate

@[expose] public section

/-!
# The union law for the prefix gates with no `hout` (the lead's port fix, 21:55 UTC)

Prior art checked (22 Dec, 22:20 UTC): `D9GateUnion.gate_union` carries `hout`; `D9SeedGate.
gate_union_tails` discharges it through `hbig` (tails of all matchings of size `k..2k−1`), which
cannot be delivered (constants seat; marked in STATUS).  No other file removes `hout`.

The fix, as the referee read MixedTransfer l. 61–68: invert the union identity over the index
`𝒯 = mid k` (matchings of size `< 2k`), not over `small k`.  Then
* every union `A ∪ B` of two small sets that is a matching lies in `𝒯`
  (`|A ∪ B| ≤ 2k − 2`), and a non-matching union vanishes on the board (`ev_nonmatching`),
  so `hout` holds outright (`hout_mid`);
* the cutoff, `c X f̃_F(U) ≡ 0` for `k ≤ |U| < 2k`, is `D9SignedCut.c_large`;
* the tree union identity is needed at seeds of size `< 2k`, so `H ≥ 2k` and the levels move
  up by `k`.

`gate_union_mid`: `g_{F++G} ≡ g_F + g_G − g_F g_G` at level `L ≥ a + 6k`, with H2 at the seeds
of size `< 2k` (named, `hF`) as its only non-numeric hypothesis.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- The inversion index: matchings of size `< 2k`. -/
def mid (k : ℕ) : Finset (Finset (E m n)) :=
  (univ : Finset (Finset (E m n))).filter fun A => IsMatching A ∧ A.card < 2 * k

lemma small_mid (k : ℕ) : small (m := m) (n := n) k ⊆ mid k := by
  intro A hA
  simp only [small, mid, mem_filter, mem_univ, true_and] at hA ⊢
  exact ⟨hA.1, by omega⟩

lemma mid_sub (k : ℕ) {T U : Finset (E m n)} (hT : T ∈ mid k) (hU : U ⊆ T) : U ∈ mid k := by
  simp only [mid, mem_filter, mem_univ, true_and] at hT ⊢
  exact ⟨hT.1.mono hU, (card_le_card hU).trans_lt hT.2⟩

/-- **`hout` for the index `mid k`**: a union of two small sets outside `mid k` is not a
matching, so the product vanishes on the board. -/
theorem hout_mid (hx : EdgeMap S x) (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (F G : List (Term m n)) (L : ℕ) :
    ∀ A ∈ small (m := m) (n := n) k, ∀ B ∈ small k, A ∪ B ∉ mid k →
      ZeroAt S v L (aG (p := p) k query sat x F A * aG k query sat x G B) := by
  intro A hA B hB hAB
  have hsm : ∀ Es ∈ small (m := m) (n := n) k, Es.card < k := fun Es hEs => by
    simp only [small, mem_filter, mem_univ, true_and] at hEs; exact hEs.2
  simp only [aG, if_pos hA, if_pos hB, c]
  set sA := ∑ U ∈ A.powerset, (-1 : Poly p σ) ^ (A.card - U.card) * fT (p := p) k query sat x F U
  set sB := ∑ U ∈ B.powerset, (-1 : Poly p σ) ^ (B.card - U.card) * fT (p := p) k query sat x G U
  have hcube : ZeroAt S v L (rename x (mon (K := ZMod p) A) * sA * (rename x (mon B) * sB) -
      rename x (mon (K := ZMod p) (A ∪ B)) * (sA * sB)) := by
    refine ZeroAt.cube fun u hu => ?_
    have h := boolMul_mon (p := p) x u hu A B
    simp only [map_sub, map_mul] at h ⊢
    rw [h]; ring
  have hm : ¬ IsMatching (A ∪ B) := by
    intro hm
    apply hAB
    simp only [mid, mem_filter, mem_univ, true_and]
    exact ⟨hm, (card_union_le _ _).trans_lt (by have := hsm A hA; have := hsm B hB; omega)⟩
  have hmain : ZeroAt S v L (rename x (mon (K := ZMod p) (A ∪ B)) * (sA * sB)) :=
    zeroAt_of_ev (by rw [map_mul, hx.ev_nonmatching hm, zero_mul])
  convert hcube.add hmain using 1
  ring

/-- H2 at the seeds of size `< 2k`, for one family, in kill form (`KillF`, the interface;
lead's ruling 22:26 UTC): at every seed `T ∈ mid k` and `U ⊆ T`, the members of size
`≤ k + H` of `globalFamily T U` are killed under `X_T` with seed offset `2|T|`.  Suppliers:
`h2mid_of_old` (the text's `X_{T′} ≡ 0` at `2|T′|`) and `h2mid_of_seeded` (`SeedH2`). -/
def H2mid (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (v : Alg (ZMod p) m n) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fam : List (Term m n)) (H : ℕ) : Prop :=
  ∀ T ∈ mid k, ∀ U ⊆ T, KillF S x v T (globalFamily T U k fam query sat) (k + H) (2 * T.card)

/-- **The text's H2 supplies `H2mid`**: `X_{T′} ≡ 0` at `2|T′|` for the members of size
`≤ k + H` (lead's ruling 22:26 UTC: the decoder counts `T′ = P ∪ Q`, `X_E` outside). -/
theorem h2mid_of_old {k H : ℕ} {query : State m n → Term m n → List (Vtx m n)}
    {sat : State m n → List (Vtx m n)} {fam : List (Term m n)}
    (h : ∀ T ∈ mid k, ∀ U ⊆ T, ∀ T' ∈ globalFamily T U k fam query sat, T'.card ≤ k + H →
      ZeroAt S v (2 * T'.card) (rename x (mon (K := ZMod p) T'))) :
    H2mid S x v k query sat fam H :=
  fun T hT U hU => (killF_of_old (h T hT U hU)).up (by omega)

lemma mid_props {k : ℕ} {T U : Finset (E m n)} (hT : T ∈ mid k) (hU : U ⊆ T) :
    IsMatching U ∧ U.card < 2 * k := by
  have := mid_sub k hT hU
  simp only [mid, mem_filter, mem_univ, true_and] at this
  exact this

/-- **The seeded form supplies `H2mid`** (cap `D ≥ 2(3k + H)`). -/
theorem h2mid_of_seeded (hx : EdgeMap S x) {k H D : ℕ}
    {query : State m n → Term m n → List (Vtx m n)}
    {sat : State m n → List (Vtx m n)} {fam : List (Term m n)} (hD : 2 * (2 * k + (k + H)) ≤ D)
    (h : ∀ T ∈ mid k, ∀ U ⊆ T, SeedH2 S x v T (globalFamily T U k fam query sat) D) :
    H2mid S x v k query sat fam H :=
  fun T hT U hU => killF_of_seeded hx (h T hT U hU)
    (by have := (mid_props hT subset_rfl).2; omega)

lemma dc_mid (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (fam : List (Term m n)) :
    ∀ T ∈ mid k, ∀ U ⊆ T, (c (fun T => rename x (mon (K := ZMod p) T))
      (fT (p := p) k query sat x fam) U).totalDegree ≤ 3 * k := fun T hT U hU =>
  (c_degree (mon_rename_degree x) fun _ _ =>
      wlsum_degree _ x _ _ (root_deg_rename _ _ k fam query sat)).trans
    (by have := (mid_props hT hU).2; omega)

lemma da_mid (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (fam : List (Term m n)) :
    ∀ T ∈ mid k, ∀ U ⊆ T, (aG (p := p) k query sat x fam U).totalDegree ≤ 3 * k := by
  intro T hT U hU
  by_cases hs : U ∈ small k
  · simp only [aG, if_pos hs]; exact dc_mid k query sat fam T hT U hU
  · simp [aG, hs]

/-- **The coefficient identities on `mid k`**: exact on the small sets; on the others the
cutoff `c X f̃(U) ≡ 0` is `c_large`. -/
theorem coeff_mid (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fam : List (Term m n)) {a cC H : ℕ}
    (hc : ∀ J ∈ fam, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hF : H2mid S x v k query sat fam H) :
    ∀ T ∈ mid k, ∀ U ⊆ T, ZeroAt S v (a + 3 * k)
      (c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x fam) U -
        aG k query sat x fam U) := by
  intro T hT U hU
  by_cases hs : U ∈ small k
  · simp only [aG, if_pos hs]; exact ZeroAt.cube (by intro u _; simp)
  · simp only [aG, if_neg hs, sub_zero]
    obtain ⟨hUm, hU2⟩ := mid_props hT hU
    have hkU : k ≤ U.card := by
      by_contra h
      exact hs (by simp only [small, mem_filter, mem_univ, true_and]; exact ⟨hUm, by omega⟩)
    have := c_large (a := a) (cC := cC) (H := H) hx Bd hv k query sat fam hkU
      hc hcH (by omega) h1 (by omega) hsat hquery (by omega)
      (fun V hV => hF V (mid_sub k hT (hV.trans hU)) V subset_rfl)
      (fun V hV => hF U (mid_sub k hT hU) V hV)
    exact this.up (by omega)

/-- The kill form at a seed `U ∈ mid k`, from `H2mid`. -/
lemma kill_mid {k H : ℕ} {query : State m n → Term m n → List (Vtx m n)}
    {sat : State m n → List (Vtx m n)} {fam : List (Term m n)}
    (hF : H2mid S x v k query sat fam H) {U : Finset (E m n)} (hU : U ∈ mid k) :
    KillF S x v U (globalFamily U U k fam query sat) (k + H) (2 * U.card) :=
  hF U hU U subset_rfl

/-- **The union law for the prefix gates, with `hout` discharged** (index `mid k`, cutoff from
`c_large`).  The only non-numeric hypothesis is H2 at the seeds of size `< 2k`. -/
theorem gate_union_mid (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F G : List (Term m n)) {a cC H L : ℕ}
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam ∈ [F, G, F ++ G], H2mid S x v k query sat fam H) :
    ZeroAt S v L (∑ A ∈ small k, aG (p := p) k query sat x (F ++ G) A -
      (∑ A ∈ small k, aG k query sat x F A + ∑ A ∈ small k, aG k query sat x G A -
        (∑ A ∈ small k, aG k query sat x F A) * ∑ A ∈ small k, aG k query sat x G A)) := by
  have hcF : ∀ J ∈ F, J.C.card ≤ cC := fun J hJ => hc J (List.mem_append_left _ hJ)
  have hcG : ∀ J ∈ G, J.C.card ≤ cC := fun J hJ => hc J (List.mem_append_right _ hJ)
  have co := fun fam hcf (hf : H2mid S x v k query sat fam H) =>
    coeff_mid (a := a) (cC := cC) (H := H) hx Bd hv k query sat fam hcf hcH fit h1 hkH hsat hquery
      fitH hf
  refine g_union_cube (boolMul_mon x) (mon_rename_degree x) (small k) (mid k) (small_mid k)
    (ℓ := a + 2 * k) (ℓ' := a + 3 * k) (δ := 3 * k) ?_
    (co F hcF (hF F (by simp))) (co G hcG (hF G (by simp)))
    (fun T hT => co (F ++ G) hc (hF (F ++ G) (by simp)) T hT T subset_rfl)
    (dc_mid k query sat G) (da_mid k query sat F)
    (fun T hT => by have := (mid_props hT subset_rfl).2; omega) (by omega) ?_ ?_ ?_
    (hout_mid hx k query sat F G L)
  · intro T hT U hU
    have hUm := mid_sub k hT hU
    have hU2 := (mid_props hT hU).2
    have kk := fun fam hfam => kill_mid (hF fam hfam) hUm
    exact (stage_union_K (e := 2 * U.card) (Dc := k + H) (c := cC) (a := a) (H := H) hx Bd hv (subset_refl U) k F G query sat (by omega) hc (by omega) le_rfl (by omega) h1 (by omega) hsat hquery
      (by omega) (kk F (by simp)) (kk G (by simp)) (kk (F ++ G) (by simp))).up (by omega)
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

/-- **Every prefix gate is idempotent, with `hout` discharged.** -/
theorem gate_idem_mid (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) {a cC H L : ℕ}
    (hc : ∀ J ∈ F, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L) (hF : H2mid S x v k query sat F H) :
    ZeroAt S v L ((∑ A ∈ small k, aG (p := p) k query sat x F A) *
      (∑ A ∈ small k, aG k query sat x F A) - ∑ A ∈ small k, aG k query sat x F A) := by
  have co := coeff_mid (a := a) (cC := cC) (H := H) hx Bd hv k query sat F hc hcH fit h1 hkH hsat
    hquery fitH hF
  have h := g_union_cube (boolMul_mon x) (mon_rename_degree x) (small k) (mid k) (small_mid k)
    (ℓ := a + 2 * k) (ℓ' := a + 3 * k) (δ := 3 * k) (f := fT (p := p) k query sat x F)
    (g := fT (p := p) k query sat x F) (u := fT (p := p) k query sat x F)
    (af := aG k query sat x F) (ag := aG k query sat x F) (au := aG k query sat x F) ?_
    co co (fun T hT => co T hT T subset_rfl) (dc_mid k query sat F) (da_mid k query sat F)
    (fun T hT => by have := (mid_props hT subset_rfl).2; omega) (by omega) ?_ ?_ ?_
    (hout_mid hx k query sat F F L)
  · convert h using 1; ring
  · intro T hT U hU
    have hUm := mid_sub k hT hU
    have hU2 := (mid_props hT hU).2
    have := stage_idem_K (e := 2 * U.card) (Dc := k + H) (c := cC) (a := a) (H := H) hx Bd hv (subset_refl U) k F query sat (by omega) hc (by omega) le_rfl
      (by omega) h1 (by omega) hsat hquery (by omega) (kill_mid hF hUm)
    simp only [fT]
    exact (by convert this using 1; ring : ZeroAt S v (a + k) _).up (by omega)
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

/-- **Gates of families with the same members agree**, H2 seeded. -/
theorem gate_same_mid (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F₁ F₂ : List (Term m n)) (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    {a cC H : ℕ} (hc : ∀ J ∈ F₁, J.C.card ≤ cC) (hcH : cC ≤ H)
    (fit : 2 * (k + cC) + 4 * k ≤ a)
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
   
    (hF₁ : H2mid S x v k query sat F₁ H) (hF₂ : H2mid S x v k query sat F₂ H) :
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
  have hUm := small_mid k hUs
  have hU2 := hcard U hUs
  exact stage_same_K (e := 2 * U.card) (Dc := k + H) (c := cC) (a := a) (H := H) hx Bd hv (subset_refl U) k F₁ F₂ h12 h21 query sat (by omega) hc
    (by omega) le_rfl (by omega) h1 (by omega) hsat hquery (by omega)
    (kill_mid hF₁ hUm) (kill_mid hF₂ hUm)

/-- **The upper equation of the odd side, with `hout` discharged**: for `J ∈ F`,
`(1 − g_F)·g_{[J]} ≡ 0`. -/
theorem gate_up_mid (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) (J : Term m n) (hJ : J ∈ F) {a cC H L : ℕ}
    (hc : ∀ J' ∈ F, J'.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam ∈ [F, [J], F ++ [J]], H2mid S x v k query sat fam H) :
    ZeroAt S v L ((1 - ∑ A ∈ small k, aG (p := p) k query sat x F A) *
      ∑ A ∈ small k, aG k query sat x [J] A) := by
  have hc' : ∀ J' ∈ F ++ [J], J'.C.card ≤ cC := fun J' h' => by
    rcases List.mem_append.mp h' with h | h
    · exact hc J' h
    · rw [List.mem_singleton.mp h]; exact hc J hJ
  have hU := gate_union_mid hx Bd hv k query sat F [J] hc' hcH fit h1 hkH hsat hquery fitH hL hF
  have hS := gate_same_mid (a := a) hx Bd hv k query sat (F ++ [J]) F
    (fun J' h' => by
      rcases List.mem_append.mp h' with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact hJ)
    (fun J' h' => List.mem_append_left _ h') hc' hcH fit h1 hkH hsat hquery fitH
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
