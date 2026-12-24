module

public import TheoremP.D9OddGate
public import TheoremP.D9PerEdge

@[expose] public section

/-!
# The gate laws and the odd side with per-edge kills (no `|C(J)|` bound)

Prior art checked (22 Dec, 22:55 UTC): `c_large`, `coeff_mid`, `gate_*_mid`, `odd_gate`,
`seed_gate_mid`, `gate_term`, `odd_gate_term`, `odd_gate_params` all carry
`|C(J)| ≤ cC ≤ H` and `2(k + cC) + … ≤ a`, inherited from the `unhit`-target stage laws.  The
`_P` versions below are the same proofs over `D9PerEdge.stage_*_P`; `hc`, `hcH`, `fit` are gone.
Port mismatch (the hand proof kills success leaves one edge at a time), not a hand-proof gap.

`gate_term_P`/`odd_gate_term_P`/`odd_gate_params_P` still take `hsingle` and `hBt` (the child
links to `termPoly J = allowedProd · ∏_{c ∈ C}(1 − X_c)`); restating those on literals is the
next step.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **Claim (ii) of the referee's ruling**: the gate coefficient at a seed of size `≥ k`
vanishes, at level `a + |E| + k`.  From `signed_root` (exact) and `stage_seed_P` (each seed-free
output `f̃(U)` against the seed-`E` output, under `X_E`); H2 in kill form
(`KillF`, the interface; suppliers `killF_of_old`, `killF_of_seeded`), for the seeds `U ⊆ E`
and for `E`. -/
theorem c_large_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) {Es : Finset (E m n)} (hk : k ≤ Es.card) {a H : ℕ}
    (h1 : 1 ≤ H) (hE : Es.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 2 * Es.card ≤ a)
    (hFV : ∀ U ⊆ Es, KillF S x v U (globalFamily U U k F query sat) (k + H) (2 * U.card))
    (hFT : ∀ U ⊆ Es, KillF S x v Es (globalFamily Es U k F query sat) (k + H) (2 * Es.card)) :
    ZeroAt S v (a + Es.card + k)
      (c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x F) Es) := by
  set g : Finset (E m n) → Poly p σ := fun U =>
    rename x (wlsum (TTree.mcut k) anySuccess 1 (root Es U k F query sat))
  have h0 : ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) * g U = 0 := by
    have := congrArg (rename x) (signed_root (p := p) hk F query sat 1)
    simpa [g, map_sum, map_mul, map_pow, map_neg, map_one] using this
  have split : c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x F) Es =
      ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) *
        (rename x (mon (K := ZMod p) Es) * (fT (p := p) k query sat x F U - g U)) +
      rename x (mon (K := ZMod p) Es) *
        ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) * g U := by
    simp only [c, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    ring
  rw [split, h0, mul_zero, add_zero]
  refine ZeroAt.sum fun U hU => ?_
  have hUE := mem_powerset.mp hU
  have hUc := card_le_card hUE
  have kV : KillF S x v U (globalFamily U U k F query sat) (k + H) (2 * Es.card) :=
    (hFV U hUE).up (by omega)
  have kT := hFT U hUE
  have hs := stage_seed_P (a := a) (H := H) hx Bd hv (subset_refl U) hUE k F query
    sat (by omega) le_rfl h1 hE hsat hquery fitH kV kT
  exact hs.left (sgn_degree _) (by omega)

/-- **The coefficient identities on `mid k`**: exact on the small sets; on the others the
cutoff `c X f̃(U) ≡ 0` is `c_large_P`. -/
theorem coeff_mid_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fam : List (Term m n)) {a H : ℕ}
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
    have := c_large_P (a := a) (H := H) hx Bd hv k query sat fam hkU
      h1 (by omega) hsat hquery (by omega)
      (fun V hV => hF V (mid_sub k hT (hV.trans hU)) V subset_rfl)
      (fun V hV => hF U (mid_sub k hT hU) V hV)
    exact this.up (by omega)

/-- **The union law for the prefix gates, with `hout` discharged** (index `mid k`, cutoff from
`c_large_P`).  The only non-numeric hypothesis is H2 at the seeds of size `< 2k`. -/
theorem gate_union_mid_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F G : List (Term m n)) {a H L : ℕ}
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam ∈ [F, G, F ++ G], H2mid S x v k query sat fam H) :
    ZeroAt S v L (∑ A ∈ small k, aG (p := p) k query sat x (F ++ G) A -
      (∑ A ∈ small k, aG k query sat x F A + ∑ A ∈ small k, aG k query sat x G A -
        (∑ A ∈ small k, aG k query sat x F A) * ∑ A ∈ small k, aG k query sat x G A)) := by
  have co := fun fam (hf : H2mid S x v k query sat fam H) =>
    coeff_mid_P (a := a) (H := H) hx Bd hv k query sat fam h1 hkH hsat hquery
      fitH hf
  refine g_union_cube (boolMul_mon x) (mon_rename_degree x) (small k) (mid k) (small_mid k)
    (ℓ := a + 2 * k) (ℓ' := a + 3 * k) (δ := 3 * k) ?_
    (co F (hF F (by simp))) (co G (hF G (by simp)))
    (fun T hT => co (F ++ G) (hF (F ++ G) (by simp)) T hT T subset_rfl)
    (dc_mid k query sat G) (da_mid k query sat F)
    (fun T hT => by have := (mid_props hT subset_rfl).2; omega) (by omega) ?_ ?_ ?_
    (hout_mid hx k query sat F G L)
  · intro T hT U hU
    have hUm := mid_sub k hT hU
    have hU2 := (mid_props hT hU).2
    have kk := fun fam hfam => kill_mid (hF fam hfam) hUm
    exact (stage_union_P (e := 2 * U.card) (Dc := k + H) (a := a) (H := H) hx Bd hv (subset_refl U) k F G query sat (by omega) le_rfl h1 (by omega) hsat hquery
      (by omega) (kk F (by simp)) (kk G (by simp)) (kk (F ++ G) (by simp))).up (by omega)
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

/-- **Every prefix gate is idempotent, with `hout` discharged.** -/
theorem gate_idem_mid_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) {a H L : ℕ}
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L) (hF : H2mid S x v k query sat F H) :
    ZeroAt S v L ((∑ A ∈ small k, aG (p := p) k query sat x F A) *
      (∑ A ∈ small k, aG k query sat x F A) - ∑ A ∈ small k, aG k query sat x F A) := by
  have co := coeff_mid_P (a := a) (H := H) hx Bd hv k query sat F h1 hkH hsat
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
    have := stage_idem_P (e := 2 * U.card) (Dc := k + H) (a := a) (H := H) hx Bd hv (subset_refl U) k F query sat (by omega) le_rfl
      h1 (by omega) hsat hquery (by omega) (kill_mid hF hUm)
    simp only [fT]
    exact (by convert this using 1; ring : ZeroAt S v (a + k) _).up (by omega)
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

/-- **Gates of families with the same members agree**, H2 seeded. -/
theorem gate_same_mid_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F₁ F₂ : List (Term m n)) (h12 : ∀ J ∈ F₁, J ∈ F₂) (h21 : ∀ J ∈ F₂, J ∈ F₁)
    {a H : ℕ}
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
  exact stage_same_P (e := 2 * U.card) (Dc := k + H) (a := a) (H := H) hx Bd hv (subset_refl U) k F₁ F₂ h12 h21 query sat (by omega)
    le_rfl h1 (by omega) hsat hquery (by omega)
    (kill_mid hF₁ hUm) (kill_mid hF₂ hUm)

/-- **The upper equation of the odd side, with `hout` discharged**: for `J ∈ F`,
`(1 − g_F)·g_{[J]} ≡ 0`. -/
theorem gate_up_mid_P (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) (J : Term m n) (hJ : J ∈ F) {a H L : ℕ}
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam ∈ [F, [J], F ++ [J]], H2mid S x v k query sat fam H) :
    ZeroAt S v L ((1 - ∑ A ∈ small k, aG (p := p) k query sat x F A) *
      ∑ A ∈ small k, aG k query sat x [J] A) := by
  have hU := gate_union_mid_P hx Bd hv k query sat F [J] h1 hkH hsat hquery fitH hL hF
  have hS := gate_same_mid_P (a := a) hx Bd hv k query sat (F ++ [J]) F
    (fun J' h' => by
      rcases List.mem_append.mp h' with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact hJ)
    (fun J' h' => List.mem_append_left _ h') h1 hkH hsat hquery fitH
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

/-- **The odd side of a depth-two OR, from the tree gates.** -/
theorem odd_gate_P {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (Js : List (Term m n)) (B : ℕ → Poly p σ) {a H L cB μ' Δ : ℕ}
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam : List (Term m n), OddFam Js fam → H2mid S x v k query sat fam H)
    (hB : ∀ i (hi : i < Js.length),
      ZeroAt S v cB (gP (p := p) k query sat x [Js[i]] ^ (p - 1) - B i))
    (hμ : (p - 1) * (2 * k) ≤ μ')
    (f1 : L + (p - 2) * (2 * k) + (p - 1) * (2 * k) ≤ 4 * μ')
    (f2 : cB + (p - 1) * (2 * k) ≤ 4 * μ') (f3 : 4 * μ' ≤ Δ) :
    JoinLaw S Δ (range Js.length) B (Yp (p := p) k query sat x Js Js.length) v := by
  set eY := (p - 1) * (2 * k)
  set s := L + (p - 2) * (2 * k)
  have hp2 := (Fact.out : p.Prime).two_le
  have dg := gP_degree (p := p) k query sat x
  have dY : ∀ fam, (gP (p := p) k query sat x fam ^ (p - 1)).totalDegree ≤ eY :=
    fun fam => pow_degree' _ (dg fam) _
  have he : 2 * k ≤ eY := by
    show 2 * k ≤ (p - 1) * (2 * k)
    exact Nat.le_mul_of_pos_left _ (by omega)
  -- idempotence and Booleanisation for every subfamily
  have idem : ∀ fam : List (Term m n), OddFam Js fam →
      ZeroAt S v L (gP (p := p) k query sat x fam * gP k query sat x fam -
        gP k query sat x fam) := fun fam hf =>
    gate_idem_mid_P hx Bd hv k query sat fam h1 hkH hsat hquery
      fitH hL (hF fam hf)
  have yb : ∀ fam : List (Term m n), OddFam Js fam →
      ZeroAt S v s (gP (p := p) k query sat x fam ^ (p - 1) - gP k query sat x fam) :=
    fun fam hf => D9.pow_idem _ (dg fam) (idem fam hf) le_rfl
  have oJ : ∀ i (hi : i < Js.length), OddFam Js [Js[i]] := fun i hi =>
    Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have memJ : ∀ i (hi : i < Js.length), ∀ J ∈ [Js[i]], J ∈ Js := fun i hi J hJ => by
    rw [List.mem_singleton.mp hJ]; exact List.getElem_mem hi
  have memT : ∀ i, ∀ J ∈ Js.take i, J ∈ Js := fun i J hJ => List.mem_of_mem_take hJ
  refine D9Assembly.odd_side (Yp (p := p) k query sat x Js) (by simp [Yp]) ?_ ?_ ?_ f3
  -- degrees
  · intro i _
    exact D9.deg_sub' ((Yp_degree k query sat x Js _).trans hμ) ((Yp_degree k query sat x Js _).trans hμ)
  -- the upper equations
  · intro i hi
    rw [mem_range] at hi
    have hm : Js.length ≠ 0 := by omega
    simp only [Yp, if_neg hm, List.take_length]
    have hJ := List.getElem_mem hi
    have hup := gate_up_mid_P hx Bd hv k query sat Js Js[i] hJ h1 hkH hsat hquery fitH hL
      (fun fam hfam => hF fam (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfam
        rcases hfam with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact oJ i hi
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))))
    have hU : ZeroAt S v s (gP (p := p) k query sat x Js -
        (gP k query sat x Js + gP k query sat x [Js[i]] -
          gP k query sat x Js * gP k query sat x [Js[i]])) := by
      have h3 := (ZeroAt.cube (p := p) (by simp) : ZeroAt S v L (0 : Poly p σ)).sub hup
      exact (by convert h3 using 1; simp only [gP]; ring : ZeroAt S v L _).up (by omega)
    have a1 := D9.union_up_Y (dg Js) (dY [Js[i]]) he hU (yb Js (Or.inl rfl))
      (yb [Js[i]] (oJ i hi))
    have a2 := (hB i hi).left (D9.deg_one_sub (dY Js)) (show cB + eY ≤ cB + eY from le_rfl)
    have := (a1.up (show s + eY ≤ 4 * μ' by omega)).sub (a2.up (by omega))
    convert this using 1; ring
  -- the selector equations
  · intro i hi
    rw [mem_range] at hi
    have hJ := List.getElem_mem hi
    have hsel : ZeroAt S v (s + eY) ((Yp (p := p) k query sat x Js (i + 1) -
        Yp k query sat x Js i) * (1 - gP k query sat x [Js[i]] ^ (p - 1))) := by
      by_cases hi0 : i = 0
      · subst hi0
        have ht : Js.take 1 = [Js[0]] := by
          rw [List.take_succ_eq_append_getElem hi]; simp
        have e1 : Yp (p := p) k query sat x Js (0 + 1) =
            gP k query sat x [Js[0]] ^ (p - 1) := by simp [Yp, ht]
        have e0 : Yp (p := p) k query sat x Js 0 = 0 := by simp [Yp]
        rw [e1, e0, sub_zero]
        refine ZeroAt.cube fun u _ => ?_
        have := pow_pred_boolean (gP (p := p) k query sat x [Js[0]]) u
        simp only [map_sub, map_mul, map_one] at this ⊢
        linear_combination (-1 : ZMod p) * this
      · have ht := List.take_succ_eq_append_getElem hi
        simp only [Yp, if_neg hi0, Nat.succ_ne_zero, if_false, ht]
        have hU := gate_union_mid_P hx Bd hv k query sat (Js.take i) [Js[i]]
          h1 hkH hsat hquery fitH hL
          (fun fam hfam => hF fam (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hfam
            rcases hfam with rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨i, rfl⟩)
            · exact oJ i hi
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
        have hmT : ∀ J ∈ Js.take i ++ [Js[i]], J ∈ Js := fun J h => by
          rcases List.mem_append.mp h with h | h
          · exact memT i J h
          · exact memJ i hi J h
        exact D9.union_sel_Y (dg _) (dg _) (dg _) (dY _) he
          ((by simpa only [gP] using hU : ZeroAt S v L _).up (by omega))
          ((idem [Js[i]] (oJ i hi)).up (by omega))
          (yb _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
          (yb _ (Or.inr (Or.inl ⟨i, rfl⟩))) (yb _ (oJ i hi))
    have dd : (Yp (p := p) k query sat x Js (i + 1) - Yp k query sat x Js i).totalDegree ≤ eY :=
      D9.deg_sub' (Yp_degree k query sat x Js _) (Yp_degree k query sat x Js _)
    have a2 := (hB i hi).left dd (show cB + eY ≤ cB + eY from le_rfl)
    have := (hsel.up (show s + eY ≤ 4 * μ' by omega)).add (a2.up (by omega))
    convert this using 1; ring

/-- **`seed_gate` with H2 in kill form**: the singleton gate equals the seed-free signed sum of
`single_H2`, at level `a + 2k`. -/
theorem seed_gate_mid_P {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a H : ℕ}
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 2 * k ≤ a)
    (hF : H2mid S x v k query sat [J] H) :
    ZeroAt S v (a + 2 * k)
      ((∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [J] query sat 0)) -
        ∑ A ∈ small k, aG (p := p) k query sat x [J] A) := by
  have hsm : ∀ Es ∈ small (m := m) (n := n) k, Es.card < k := fun Es hEs => by
    simp only [small, mem_filter, mem_univ, true_and] at hEs; exact hEs.2
  show ZeroAt S v (a + 2 * k) ((∑ E' ∈ small k, _) - _)
  rw [← sum_sub_distrib]
  refine ZeroAt.sum fun Es hEs => ?_
  simp only [aG, if_pos hEs, c, fT, ← mul_sub, ← sum_sub_distrib, ← mul_sub, mul_sum]
  refine ZeroAt.sum fun U hU => ?_
  have hUE := mem_powerset.mp hU
  have hEk := hsm Es hEs
  have hUc := card_le_card hUE
  have hs := stage_seed_P (e := 2 * Es.card) (Dc := k + H) (a := a) (H := H) hx Bd hv
    (subset_refl U) hUE k [J] query sat (by omega) le_rfl
    h1 (by omega) hsat hquery (by omega)
    ((hF U (small_mid k (small_sub k hEs hUE)) U subset_rfl).up (by omega))
    (hF Es (small_mid k hEs) U hUE)
  have := (hs.left (y := -(-1 : Poly p σ) ^ (Es.card - U.card)) (a := 0)
    (by rw [totalDegree_neg]; exact sgn_degree _) (show a + Es.card + k + 0 ≤ a + 2 * k by omega))
  rw [singleton_weights]
  convert this using 1
  ring

/-- **The singleton gate is its term polynomial**: from `single_H2`'s conclusion (`hsingle`, the
third seat's, named here so that its own H2 form can change) and `seed_gate_mid_P`. -/
theorem gate_term_P {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a H aS c : ℕ}
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 2 * k ≤ a)
    (hF : H2mid S x v k query sat [J] H)
    (hsingle : ZeroAt S v aS
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (unhit J.C)))
    (hcS : aS ≤ c) (hcG : a + 2 * k ≤ c) :
    ZeroAt S v c (gP (p := p) k query sat x [J] - rename x (termPoly J)) := by
  have hG := seed_gate_mid_P hx Bd hv k J query sat h1 hkH hsat hquery fitH hF
  have := (hsingle.up hcS).sub (hG.up hcG)
  convert this using 1
  simp only [gP, termPoly, unhit, map_mul]
  ring

/-- **The odd side with `hB` reduced to the term links** and the fits chosen:
`μ′ = L + c + 2k(p−1)`, budget `4μ′`.  Named: `H2mid` per subfamily, `hsingle` (`single_H2`'s
conclusion per child), and `hBt`, the odd child against its term polynomial
(`B_i ≡ rename x (termPoly J_i)`, item 8). -/
theorem odd_gate_term_P {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (Js : List (Term m n)) (B : ℕ → Poly p σ) {a H L aS c : ℕ}
    (h1 : 1 ≤ H) (hkH : 2 * k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 4 * k ≤ a)
    (hL : a + 6 * k ≤ L)
    (hF : ∀ fam : List (Term m n), OddFam Js fam → H2mid S x v k query sat fam H)
    (hsingle : ∀ i (hi : i < Js.length), ZeroAt S v aS
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [Js[i]] query sat 0) -
        rename x (allowedProd (p := p) Js[i].A Js[i].H) * rename x (unhit Js[i].C)))
    (hBt : ∀ i (hi : i < Js.length), ZeroAt S v c (rename x (termPoly Js[i]) - B i))
    (hcS : aS ≤ c) (hcL : L + (p - 2) * (2 * k) ≤ c) :
    JoinLaw S (4 * (L + c + (p - 1) * (2 * k))) (range Js.length) B
      (Yp (p := p) k query sat x Js Js.length) v := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hmem : ∀ i (hi : i < Js.length), ∀ J ∈ [Js[i]], J ∈ Js := fun i hi J hJ => by
    rw [List.mem_singleton.mp hJ]; exact List.getElem_mem hi
  have oJ : ∀ i (hi : i < Js.length), OddFam Js [Js[i]] := fun i hi =>
    Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  refine odd_gate_P (cB := c) hx Bd hv k query sat Js B h1 hkH hsat hquery fitH hL hF
    (fun i hi => ?_) (by nlinarith) (by nlinarith) (by nlinarith) le_rfl
  have hT := gate_term_P (a := a) (H := H) (c := c) hx Bd hv k Js[i] query sat
    h1 (by omega) hsat hquery (by omega) (hF _ (oJ i hi)) (hsingle i hi) hcS
    (by omega)
  have hI := gate_idem_mid_P hx Bd hv k query sat [Js[i]]
    h1 hkH hsat hquery fitH hL (hF _ (oJ i hi))
  have hY := D9.pow_idem _ (gP_degree (p := p) k query sat x [Js[i]]) hI hcL
  have := (hY.add hT).add (hBt i hi)
  convert this using 1
  ring

/-- **The odd side at concrete parameters**: `H = 2k`, `a = 10k`, `L = 16k`, `single_H2` at
`aS = 9k` (its fits hold there with `Hb = 2k`, `|C| ≤ 2k`), `c = 2k(p + 6)`; the join law holds
at budget `8k(2p + 13)`.  Assumes `|C(J)| ≤ 2k` and saturation and query lists of length
`≤ 2k`.  (Tails cap `D = 10k = 6k + 2H`; the decoder's `12D ≤ n′` is `120k ≤ n′`.) -/
theorem odd_gate_params_P {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (hk : 1 ≤ k) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (Js : List (Term m n)) (B : ℕ → Poly p σ)
    (hsat : ∀ st, (sat st).length ≤ 2 * k)
    (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    (hF : ∀ fam : List (Term m n), OddFam Js fam → H2mid S x v k query sat fam (2 * k))
    (hsingle : ∀ i (hi : i < Js.length), ZeroAt S v (9 * k)
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [Js[i]] query sat 0) -
        rename x (allowedProd (p := p) Js[i].A Js[i].H) * rename x (unhit Js[i].C)))
    (hBt : ∀ i (hi : i < Js.length),
      ZeroAt S v (2 * k * (p + 6)) (rename x (termPoly Js[i]) - B i)) :
    JoinLaw S (8 * k * (2 * p + 13)) (range Js.length) B
      (Yp (p := p) k query sat x Js Js.length) v := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h := odd_gate_term_P (a := 10 * k) (H := 2 * k) (L := 16 * k) (aS := 9 * k)
    (c := 2 * k * (p + 6)) hx Bd hv k query sat Js B (by omega) le_rfl
    hsat hquery (by omega) (by omega) hF hsingle hBt (by nlinarith) (by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith)
  have he : 4 * (16 * k + 2 * k * (p + 6) + (p - 1) * (2 * k)) = 8 * k * (2 * p + 13) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rwa [he] at h

end TheoremP.Mobius.Leaves
