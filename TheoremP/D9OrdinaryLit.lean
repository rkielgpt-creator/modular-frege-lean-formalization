module

public import TheoremP.D9Main

@[expose] public section

/-!
# The ordinary side's `GateLit` data (literal port)

Prior art checked (22 Dec, 23:35 UTC): `D9Main.GateLit` (companion reader) takes, for a depth-two
OR, an ordinary-side polynomial `Ao` with its degree, Booleanity, one local test `C` of cost
`≤ Tc` and its join law on the ordinary children `u` as data.  `D9Assembly.ordinary_side`
(Bridge, one rank approximation plus `flatten`) produces exactly such `Ao, C` from small join laws
on a flattened family; `NetJoin.choose_two` does the same for the old (non-literal) port, with
the cost bounded by `limitCost`.  Nothing builds the `GateLit` disjunct from `ordinary_side`, nor
supplies the small laws in the literal setting.  This file does both; `D9Main` and the other
seats' files are untouched.

The text: MixedTransfer (MT) at f91ee2dc, `continuation/MixedTransfer.md` l. 95: "The remaining
children of a depth-two OR flatten to signed depth-zero gates or signed MODs of degree at most
`p−1`, exactly as in Bridge.  Apply the one ordinary approximation of cost `a₀` on that flattened
list. To lift it back, for each original positive child `B` use its least implication at `2a₀`
… These cost at most `2a+2a₀` … There is only one local error test per gate."

* `gateLit_ord`: from Bridge's hypotheses (control, window, room) and small laws at budget
  `b ≤ aC` for the ordinary children on a flattened family `f` on `w = ⋃_{i∈u} q i`
  (`deg ≤ p−1`, `|w| ≤ 2^r`), there is `Ao` with the second disjunct of `GateLit` for the fused
  value `1 − (1 − Y_F)(1 − Ao)` at `Tc = limitCost r (dim W) κ`.
* `room_d9`: Bridge's room `t(p−1)² + (p−1) + η ≤ 16Δ`, `p−1 ≤ η` at `d9_main`'s constants.
* `gateLit_ord_d9`: `gateLit_ord` at `d9_main`'s constants (`D = 16Δ`, `η`, `Δ`, `t = 6(r+1)`).
* the small laws (MT l. 95, "for each original positive child"): `small_single` (a Boolean
  child that is its own flattened entry, `q i = {i}`: signed inputs, constants and MODs) and
  `small_bottom` (a positive bottom OR of a list term, flattened to its literal children, at
  budget `2k(p+7) ≤ aC` on all of `T`); `small_of` combines them.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate TheoremP.Graded.D9Assembly RankApprox
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- **The ordinary side as `GateLit` data** (MT l. 95; Bridge's `ordinary_side`). -/
theorem gateLit_ord {D η H κ r t k : ℕ} {W Z T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hc : Control S D η H κ) (win : GoodWindow S D η H W Z)
    (hη : p - 1 ≤ η) (ht : t = 6*(r+1)) (hroom : t*(p-1)*(p-1) + (p-1) + η ≤ D)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {γ ι J : Type} (Js : γ → List (Term m n)) {A : ι → Poly p σ} (g : γ) (ch : ℕ → ι)
    (hch : ∀ j (hj : j < (Js g).length), A (ch j) = gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1))
    {u : Finset ι} {f : J → Poly p σ} {w : Finset J} {q : ι → Finset J} {b : ℕ}
    (hw : w = u.biUnion q) (hf : ∀ j ∈ w, (f j).totalDegree ≤ p - 1) (hwc : w.card ≤ 2^r)
    (hsmall : ∀ v ∈ T, ∀ i ∈ u, JoinLaw S b (q i) f (A i) v) (hb : b ≤ aC p t) :
    ∃ Ao : Poly p σ, GateLit S x W T t (limitCost r (Module.finrank (ZMod p) W) κ) k query sat
      Js A ((range (Js g).length).image ch ∪ u)
      (1 - (1 - Yp (p := p) k query sat x (Js g) (Js g).length) * (1 - Ao)) := by
  obtain ⟨Ao, C, hdeg, hbool, hlaw, hcost⟩ :=
    ordinary_side (S := T) (a := aC p t) hc win hw hf hη (by omega) hroom hsmall hb
  refine ⟨Ao, Or.inr ⟨g, _, u, ch, Ao, rfl, rfl, hch, rfl, hdeg, hbool, C, hcost.trans ?_, hlaw⟩⟩
  rw [limitCost, ← ht]
  have hpow : (w.card+1)^3 ≤ (2^r+1)^4 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hwc 1) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  gcongr

/-- **Bridge's room at `d9_main`'s constants** (`D = 16Δ`, `η = LC·R^(d−2)`, `Δ = LC·R^(d−1)`). -/
theorem room_d9 {d r t η Δ : ℕ} (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hη : η = LC p * (rate p t)^(d-2))
    (hΔ : Δ = LC p * (rate p t)^(d-1)) :
    p - 1 ≤ η ∧ t*(p-1)*(p-1) + (p-1) + η ≤ 16 * Δ := by
  have hp := (Fact.out : p.Prime).two_le
  have hR := positive (show 1 ≤ t by omega) p
  have hL : p - 1 ≤ LC p := by unfold LC; exact Nat.le_mul_of_pos_left _ (by norm_num)
  have ha : p - 1 ≤ η := by
    rw [hη]; exact le_trans hL (Nat.le_mul_of_pos_right _ (pow_pos hR _))
  have hD : η ≤ Δ := by
    rw [hη, hΔ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (by omega))
  have hstep : LC p * rate p t ≤ Δ := by
    rw [hΔ]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hx : LC p * rate p t = 2^40 * (rate p t * (p-1)) := by unfold LC; ring
  have hz := Nat.le_mul_of_pos_right (rate p t) (show 0 < p - 1 by omega)
  refine ⟨ha, ?_⟩
  change rate p t * (p-1) + (p-1) + η ≤ 16 * Δ
  omega

/-- **`gateLit_ord` at `d9_main`'s constants.** -/
theorem gateLit_ord_d9 {d r t η Δ H κ k : ℕ} {W Z T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hη : η = LC p * (rate p t)^(d-2))
    (hΔ : Δ = LC p * (rate p t)^(d-1))
    (hc : Control S (16*Δ) η H κ) (win : GoodWindow S (16*Δ) η H W Z)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {γ ι J : Type} (Js : γ → List (Term m n)) {A : ι → Poly p σ} (g : γ) (ch : ℕ → ι)
    (hch : ∀ j (hj : j < (Js g).length), A (ch j) = gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1))
    {u : Finset ι} {f : J → Poly p σ} {w : Finset J} {q : ι → Finset J} {b : ℕ}
    (hw : w = u.biUnion q) (hf : ∀ j ∈ w, (f j).totalDegree ≤ p - 1) (hwc : w.card ≤ 2^r)
    (hsmall : ∀ v ∈ T, ∀ i ∈ u, JoinLaw S b (q i) f (A i) v) (hb : b ≤ aC p t) :
    ∃ Ao : Poly p σ, GateLit S x W T t (limitCost r (Module.finrank (ZMod p) W) κ) k query sat
      Js A ((range (Js g).length).image ch ∪ u)
      (1 - (1 - Yp (p := p) k query sat x (Js g) (Js g).length) * (1 - Ao)) := by
  obtain ⟨ha, hroom⟩ := room_d9 (p := p) hd ht hη hΔ
  exact gateLit_ord hc win ha ht hroom query sat Js g ch hch hw hf hwc hsmall hb

/-! ## The small laws of the ordinary children (MT l. 95) -/

/-- A Boolean child that is its own flattened entry (`q i = {i}`, `f = A`): any budget. -/
theorem small_single {ι : Type} {A : ι → Poly p σ} {b : ℕ} {v : Alg (ZMod p) m n} (i : ι)
    (hB : Boolean (A i)) : JoinLaw S b {i} A (A i) v :=
  LocalGate.singleton i hB

/-- **A positive bottom OR of a list term, flattened to its literal children** (the bottom case
of `ors_lit`): its law on its children at budget `aC` holds on all of `T`. -/
theorem small_bottom (hx : EdgeMap S x) (Bd : Board S x) {T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hT : T ≤ S.A 0) {t k : ℕ} (hkC : k ≤ kC t)
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    {γ ι : Type} {Js : γ → List (Term m n)}
    (hF : ∀ v ∈ T, ∀ g fam, OddFamL (Js g) fam → H2mid S x v k query sat fam (2 * k))
    {A : ι → Poly p σ} {s : Finset ι} (g : γ) (j : ℕ) (hj : j < (Js g).length)
    (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) (Tl : ι → Finset (E m n))
    (hJ : (Js g)[j] = termOf Jset Hs) (hHs : Hs.card < k) (hl : ∀ c ∈ s, Literal S x (A c) (Tl c))
    (hsub : ∀ c ∈ s, Tl c ⊆ Jset) (hcov : ∀ e ∈ Jset, ∃ c ∈ s, e ∈ Tl c) :
    ∀ v ∈ T, JoinLaw S (aC p t) s A (1 - gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1)) v := by
  intro v hv
  have hp2 := (Fact.out : p.Prime).two_le
  have hbot : 2 * k * (p + 7) ≤ aC p t := by unfold aC; nlinarith
  obtain ⟨hA, hedges, hcover, hcoverC⟩ := termOf_lits (I := s) (T := Tl) Jset Hs hsub hcov
  rw [← hJ] at hA hedges hcover hcoverC
  have hJH : ((Js g)[j]).H.card < k := by rw [hJ]; exact hHs
  exact JoinLaw.mono (bottom_lit_params hx Bd (hT hv) k _ hJH hA query sat hsat hquery
    (hF v hv g _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))
    (hF v hv g _ (Or.inr ⟨j, hj, rfl⟩)) hl hedges hcover hcoverC) hbot

/-- **The small laws of all ordinary children** (`f = A`, `J = ι`): each child `i ∈ u` is either
Boolean with `q i = {i}`, or a positive bottom OR of a list term whose literal children are
`q i` (the `GateLit` bottom data). -/
theorem small_of (hx : EdgeMap S x) (Bd : Board S x) {T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hT : T ≤ S.A 0) {t k : ℕ} (hkC : k ≤ kC t)
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    {γ ι : Type} {Js : γ → List (Term m n)}
    (hF : ∀ v ∈ T, ∀ g fam, OddFamL (Js g) fam → H2mid S x v k query sat fam (2 * k))
    {A : ι → Poly p σ} {u : Finset ι} {q : ι → Finset ι}
    (hu : ∀ i ∈ u, (q i = {i} ∧ Boolean (A i)) ∨
      (∃ g j, ∃ hj : j < (Js g).length, A i = 1 - gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1) ∧
        ∃ (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) (Tl : ι → Finset (E m n)),
          (Js g)[j] = termOf Jset Hs ∧ Hs.card < k ∧ (∀ c ∈ q i, Literal S x (A c) (Tl c)) ∧
          (∀ c ∈ q i, Tl c ⊆ Jset) ∧ (∀ e ∈ Jset, ∃ c ∈ q i, e ∈ Tl c))) :
    ∀ v ∈ T, ∀ i ∈ u, JoinLaw S (aC p t) (q i) A (A i) v := by
  intro v hv i hi
  rcases hu i hi with ⟨hq, hB⟩ | ⟨g, j, hj, he, Jset, Hs, Tl, hJ, hHs, hl, hsub, hcov⟩
  · rw [hq]; exact small_single i hB
  · rw [he]
    exact small_bottom hx Bd hT hkC hsat hquery hF g j hj Jset Hs Tl hJ hHs hl hsub hcov v hv

end TheoremP.Mobius.Leaves
