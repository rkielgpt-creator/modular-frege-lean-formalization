module

public import TheoremP.D9GateMid
public import TheoremP.D9Assembly
public import TheoremP.D9Idem

@[expose] public section

/-!
# The odd side of a depth-two OR from the prefix gates (wiring `D9GateMid` into `odd_side`)

Prior art checked (22 Dec, 22:15 UTC): `D9Assembly.odd_side` takes the prefix chain's `deg`,
`up` and `sel` as hypotheses; `D9Join.union_sel_Y`/`union_up_Y`/`pow_idem` turn the `g`-level
laws into them; no file on main or the port branches instantiates them with the tree gates.

For an ordered odd-side list `Js` with children `B i`, the prefix gates are
`gP (Js.take i) = Σ_{A small} aG (Js.take i) A` and the chain is `Yp i = gP(Js.take i)^{p−1}`
(`Yp 0 = 0`).  From `D9GateMid` (union law, idempotence, upper equation, all with `hout`
discharged) and Booleanisation at every prime (`D9.pow_idem`):
* `up`:  `(1 − Y_m)·B_i ≡ 0` from `gate_up_mid` for `(Js, J_i)`;
* `sel`: `(Y_{i+1} − Y_i)(1 − B_i) ≡ 0` from `gate_union_mid` for `(Js.take i, [J_i])` and
  `gate_idem_mid` for `[J_i]` (for `i = 0`, exact Booleanity of `Y_{[J_0]}`).
Both use the link of the singleton gate to its child, `Y_{[J_i]} ≡ B_i` at level `cB`, which
is named (`hB`; it is item 8, `Y ≡ Dℓ` with the bottom factorisation, not a tree fact).

**`odd_gate`**: the join law `JoinLaw S Δ (range m) B (Yp m)` for the odd side.  Named:
`H2mid` (kill form; suppliers `h2mid_of_old`, `h2mid_of_seeded`) for every subfamily of `Js`,
and `hB`.  Everything else is proved.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {v : Alg (ZMod p) m n}

/-- The prefix gate polynomial of a family. -/
def gP (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (x : E m n → σ) (fam : List (Term m n)) : Poly p σ :=
  ∑ A ∈ small k, aG (p := p) k query sat x fam A

/-- The Booleanised prefix chain, `Yp 0 = 0`. -/
def Yp (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (x : E m n → σ) (Js : List (Term m n)) (i : ℕ) :
    Poly p σ :=
  if i = 0 then 0 else gP (p := p) k query sat x (Js.take i) ^ (p - 1)

lemma gP_degree (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (x : E m n → σ) (fam : List (Term m n)) :
    (gP (p := p) k query sat x fam).totalDegree ≤ 2 * k := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun A hA => ?_)
  have hcA : A.card < k := by
    simp only [small, mem_filter, mem_univ, true_and] at hA; exact hA.2
  simp only [aG, if_pos hA]
  refine (c_degree (mon_rename_degree x) fun U _ =>
    wlsum_degree _ x _ _ (root_deg_rename U U k fam query sat)).trans ?_
  omega

lemma pow_degree' (g : Poly p σ) {e : ℕ} (h : g.totalDegree ≤ e) (j : ℕ) :
    (g ^ j).totalDegree ≤ j * e :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h)

lemma Yp_degree (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (x : E m n → σ) (Js : List (Term m n)) (i : ℕ) :
    (Yp (p := p) k query sat x Js i).totalDegree ≤ (p - 1) * (2 * k) := by
  unfold Yp
  split_ifs
  · simp
  · exact pow_degree' _ (gP_degree k query sat x _) _

/-- The subfamilies of the odd-side list on which the gate laws are used: the list itself,
its prefixes, its singletons, `take i ++ [J_i]` and `Js ++ [J_i]` (at most `4m + 2` lists, so
the decoder's union over them costs a factor `4m + 2`). -/
def OddFam (Js fam : List (Term m n)) : Prop :=
  fam = Js ∨ (∃ i, fam = Js.take i) ∨ (∃ i, ∃ hi : i < Js.length, fam = [Js[i]]) ∨
    (∃ i, ∃ hi : i < Js.length, fam = Js.take i ++ [Js[i]]) ∨
    (∃ i, ∃ hi : i < Js.length, fam = Js ++ [Js[i]])

lemma oddFam_sub {Js fam : List (Term m n)} (h : OddFam Js fam) : ∀ J ∈ fam, J ∈ Js := by
  intro J hJ
  rcases h with rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact hJ
  · exact List.mem_of_mem_take hJ
  · rw [List.mem_singleton.mp hJ]; exact List.getElem_mem hi
  · rcases List.mem_append.mp hJ with h | h
    · exact List.mem_of_mem_take h
    · rw [List.mem_singleton.mp h]; exact List.getElem_mem hi
  · rcases List.mem_append.mp hJ with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact List.getElem_mem hi

/-- **The odd side of a depth-two OR, from the tree gates.** -/
theorem odd_gate {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (Js : List (Term m n)) (B : ℕ → Poly p σ) {a cC H L cB μ' Δ : ℕ}
    (hc : ∀ J ∈ Js, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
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
  have hcf : ∀ fam : List (Term m n), (∀ J ∈ fam, J ∈ Js) → ∀ J ∈ fam, J.C.card ≤ cC :=
    fun fam hf J hJ => hc J (hf J hJ)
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
    gate_idem_mid hx Bd hv k query sat fam (hcf fam (oddFam_sub hf)) hcH fit h1 hkH hsat hquery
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
    have hup := gate_up_mid hx Bd hv k query sat Js Js[i] hJ hc hcH fit h1 hkH hsat hquery fitH hL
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
        have hU := gate_union_mid hx Bd hv k query sat (Js.take i) [Js[i]]
          (fun J h => by
            rcases List.mem_append.mp h with h | h
            · exact hc J (memT i J h)
            · exact hc J (memJ i hi J h))
          hcH fit h1 hkH hsat hquery fitH hL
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

/-! ### The bottom link `hB` and the fits -/

/-- **`seed_gate` with H2 in kill form**: the singleton gate equals the seed-free signed sum of
`single_H2`, at level `a + 2k`. -/
theorem seed_gate_mid {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a cC H : ℕ}
    (hc : J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 2 * k ≤ a)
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
  have hs := stage_seed_K (e := 2 * Es.card) (Dc := k + H) (a := a) (c := cC) (H := H) hx Bd hv
    (subset_refl U) hUE k [J] query sat (by omega) (by simpa using hc) (by omega) le_rfl
    (by omega) h1 (by omega) hsat hquery (by omega)
    ((hF U (small_mid k (small_sub k hEs hUE)) U subset_rfl).up (by omega))
    (hF Es (small_mid k hEs) U hUE)
  have := (hs.left (y := -(-1 : Poly p σ) ^ (Es.card - U.card)) (a := 0)
    (by rw [totalDegree_neg]; exact sgn_degree _) (show a + Es.card + k + 0 ≤ a + 2 * k by omega))
  rw [singleton_weights]
  convert this using 1
  ring

/-- **The singleton gate is its term polynomial**: from `single_H2`'s conclusion (`hsingle`, the
third seat's, named here so that its own H2 form can change) and `seed_gate_mid`. -/
theorem gate_term {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a cC H aS c : ℕ}
    (hc : J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 2 * k ≤ a)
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
  have hG := seed_gate_mid hx Bd hv k J query sat hc hcH fit h1 hkH hsat hquery fitH hF
  have := (hsingle.up hcS).sub (hG.up hcG)
  convert this using 1
  simp only [gP, termPoly, unhit, map_mul]
  ring

/-- **The odd side with `hB` reduced to the term links** and the fits chosen:
`μ′ = L + c + 2k(p−1)`, budget `4μ′`.  Named: `H2mid` per subfamily, `hsingle` (`single_H2`'s
conclusion per child), and `hBt`, the odd child against its term polynomial
(`B_i ≡ rename x (termPoly J_i)`, item 8). -/
theorem odd_gate_term {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (Js : List (Term m n)) (B : ℕ → Poly p σ) {a cC H L aS c : ℕ}
    (hc : ∀ J ∈ Js, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 4 * k ≤ a)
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
  refine odd_gate (cB := c) hx Bd hv k query sat Js B hc hcH fit h1 hkH hsat hquery fitH hL hF
    (fun i hi => ?_) (by nlinarith) (by nlinarith) (by nlinarith) le_rfl
  have hcJ : Js[i].C.card ≤ cC := hc _ (List.getElem_mem hi)
  have hT := gate_term (a := a) (cC := cC) (H := H) (c := c) hx Bd hv k Js[i] query sat hcJ hcH
    (by omega) h1 (by omega) hsat hquery (by omega) (hF _ (oJ i hi)) (hsingle i hi) hcS
    (by omega)
  have hI := gate_idem_mid hx Bd hv k query sat [Js[i]] (fun J hJ => hc J (hmem i hi J hJ)) hcH
    fit h1 hkH hsat hquery fitH hL (hF _ (oJ i hi))
  have hY := D9.pow_idem _ (gP_degree (p := p) k query sat x [Js[i]]) hI hcL
  have := (hY.add hT).add (hBt i hi)
  convert this using 1
  ring

/-! ### `support_killF` into `H2mid`, and the concrete parameters -/

/-- **The decoder's kill form gives `H2mid`** (the conclusion of `D9SupportKill.support_killF`
with `ks = 2k`, offset raised from `|T|` to `2|T|` by `KillF.up`). -/
theorem h2mid_of_killF {k H : ℕ} {query : State m n → Term m n → List (Vtx m n)}
    {sat : State m n → List (Vtx m n)} {fam : List (Term m n)} {x : E m n → σ}
    (h : ∀ Es : Finset (E m n), IsMatching Es → Es.card < 2 * k → ∀ U ⊆ Es,
      KillF S x v Es (globalFamily Es U k fam query sat) (k + H) Es.card) :
    H2mid S x v k query sat fam H := by
  intro T hT U hU
  have := mid_props hT subset_rfl
  exact (h T this.1 this.2 U hU).up (by omega)

/-- **The odd side at concrete parameters**: `H = 2k`, `a = 10k`, `L = 16k`, `single_H2` at
`aS = 9k` (its fits hold there with `Hb = 2k`, `|C| ≤ 2k`), `c = 2k(p + 6)`; the join law holds
at budget `8k(2p + 13)`.  Assumes `|C(J)| ≤ 2k` and saturation and query lists of length
`≤ 2k`.  (Tails cap `D = 10k = 6k + 2H`; the decoder's `12D ≤ n′` is `120k ≤ n′`.) -/
theorem odd_gate_params {x : E m n → σ} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (hk : 1 ≤ k) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (Js : List (Term m n)) (B : ℕ → Poly p σ)
    (hc : ∀ J ∈ Js, J.C.card ≤ 2 * k) (hsat : ∀ st, (sat st).length ≤ 2 * k)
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
  have h := odd_gate_term (a := 10 * k) (cC := 2 * k) (H := 2 * k) (L := 16 * k) (aS := 9 * k)
    (c := 2 * k * (p + 6)) hx Bd hv k query sat Js B hc le_rfl (by omega) (by omega) le_rfl
    hsat hquery (by omega) (by omega) hF hsingle hBt (by nlinarith) (by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith)
  have he : 4 * (16 * k + 2 * k * (p + 6) + (p - 1) * (2 * k)) = 8 * k * (2 * p + 13) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rwa [he] at h

end TheoremP.Mobius.Leaves

namespace TheoremP.Graded.D9Assembly
open RankApprox ModFrege

/-- **The budget with the odd side's cost `8k(2p + 13)`** in place of `aC = 40k + 4k(p−1)`:
`3·8k(2p+13) + 2a₀ ≤ LR` at every prime. -/
theorem budget_odd {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    3 * (8 * kC t * (2 * p + 13)) + 2 * a0C p t ≤ LC p * rate p t := by
  unfold a0C LC kC rate
  obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by omega⟩
  have hp' : p = q + 2 := by omega
  rw [hq, hp']
  nlinarith [Nat.zero_le t, Nat.zero_le q, Nat.zero_le (q * t), Nat.zero_le (q * q * t)]

end TheoremP.Graded.D9Assembly
