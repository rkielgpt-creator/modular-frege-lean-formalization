module

public import TheoremP.D9Orig

@[expose] public section

/-!
# The net on the alive lists: killed ORs are constants (`d9_netS`, `d9_finalS`, `d9_phpS`)

Prior art checked (23 Dec, 00:50 UTC): `d9_mainS` (D9MainS, mine) runs the H2 tree on
`stageFamNet`, with `GateLit` reading the alive lists `aliveFamily ρ (netBase g)`; `d9_net`,
`d9_final`, `d9_php` (mine) still go through `d9_main` and `netLists`.  `small_single`,
`small_bottom`, `gateLit_ord_d9` (D9OrdinaryLit) are used as they are.  `alive_termOf_iff`
(D9Orig): an OR's term is killed by `ρ` iff one of its literals has an edge in `ρ.fixed`, so that
literal is the constant 1 under `ρ`.  The A3-50 hold on `hbotd`/`hlist` is lifted (lead).
No other seat's file is edited.

* `GateLitC`: `GateLit` or the **constant branch** (`y = 1` and some child has value `1` at the
  system: `S.ev (A c) = 1`).  `ors_litC`: `OrData` for it (left, `Y = 0`).
* `joinLaw_one`, `joinLaw_zero`: an OR with a child of value 1 has the law with value 1; a
  child of value 0 with no flattened entries has the law with value 0.
* `d9_mainFC`, `d9_mainSC`: `d9_mainF`/`d9_mainS` with `GateLitC`.
* **`d9_netS`**: `d9_net` on the alive lists.  A predicate `kill` on the depth-1 ORs: an alive OR
  gives its term data in the alive lists (`hbotd`), a killed OR has a child of value 1 (`hkill`);
  a depth-2 OR lists its alive odd children (`hlist` on `(odd G i).filter (¬ kill ∘ base)`).
  Killed ORs get the value 1 (constant branch); a killed odd child has value 0 and joins the
  ordinary side with no flattened entries (`joinLaw_zero`); a positive child that is a killed OR
  has the law with value 1 (`joinLaw_one`).
* `netAlive_odd`, `netAlive_bot`: `hlist`/`hbotd` on `aliveFamily ρ (netBase …)`.
* **`d9_finalS`**: `d9_final` on the alive lists, `kill j := ¬ Alive ρ (botBase j)`; `hlit` is
  literal-or-constant (a literal whose mark meets `ρ.fixed` is the constant 1; otherwise the
  literal on the residual).  `alive_termOf_iff` turns killed into "some literal is fixed".
* **`d9_phpS`**: `d9_php` on the alive lists, from original-board `Lt₀` (`orig_inputs`): first
  matching, dense sets and the input as in `d9_php`; remaining inputs `hsatL`, `hqueryL`, `hsat`,
  `hwords`, `hinj` (stated on `stageFamNet`) and `realize` with the literal-or-constant `hlit`.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate TheoremP.Graded.D9Assembly RankApprox
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- `GateLit` with the constant branch for an OR killed by the restriction. -/
def GateLitC (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ)
    (W T : Submodule (ZMod p) (Alg (ZMod p) m n)) (t Tc k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {γ ι : Type} (Js : γ → List (Term m n)) (A : ι → Poly p σ) (s : Finset ι)
    (y : Poly p σ) : Prop :=
  GateLit S x W T t Tc k query sat Js A s y ∨ (y = 1 ∧ ∃ c ∈ s, S.ev (A c) = 1)

/-- A child of value 1 at the system gives the law with value 1. -/
theorem joinLaw_one {ι : Type} {Δ : ℕ} {s : Finset ι} {A : ι → Poly p σ} {v : Alg (ZMod p) m n}
    {c : ι} (hc : c ∈ s) (h1 : S.ev (A c) = 1) : JoinLaw S Δ s A 1 v := by
  refine ⟨fun j _ => ?_, fun r z _ hz => ?_⟩
  · simp only [sub_self, zero_mul]; unfold ZeroAt; simp
  · have := hz c hc
    unfold ZeroAt at this ⊢
    rw [map_mul, h1, mul_one] at this
    rw [mul_one]
    exact S.monoR (Nat.le_add_right r Δ) this

/-- A child of value 0 with no entries: the law with value 0. -/
theorem joinLaw_zero {ι : Type} {Δ : ℕ} {A : ι → Poly p σ} {v : Alg (ZMod p) m n} :
    JoinLaw S Δ (∅ : Finset ι) A 0 v :=
  ⟨fun j hj => by simp at hj, fun r z _ _ => by unfold ZeroAt; simp⟩

/-- **`OrData` for `GateLitC`.** -/
theorem ors_litC (hx : EdgeMap S x) (Bd : Board S x) {W T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hT : T ≤ S.A 0) {t Tc k : ℕ} (hk1 : 1 ≤ k) (hkC : k ≤ kC t)
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    {γ ι : Type} {Js : γ → List (Term m n)}
    (hF : ∀ v ∈ T, ∀ g fam, OddFamL (Js g) fam → H2mid S x v k query sat fam (2 * k))
    {A : ι → Poly p σ} {s : Finset ι} {y : Poly p σ}
    (h : GateLitC S x W T t Tc k query sat Js A s y) :
    OrData S W T t Tc (aC p t) (a0C p t) (muC p t) A s y := by
  rcases h with h | ⟨rfl, c, hc, h1⟩
  · exact ors_lit hx Bd hT hk1 hkC hsat hquery hF h
  · left
    have hgW : gap W W = 0 := by unfold gap; rw [inf_idem]; exact Nat.sub_self _
    refine ⟨0, by ring, by simp, by simp [Boolean], W, by rw [hgW]; simp, fun v _ _ => ?_⟩
    rw [sub_zero]; exact joinLaw_one hc h1

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {m n b : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`d9_mainF` with `GateLitC`.** -/
theorem d9_mainFC (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {γ : Type} [Fintype γ] (hγ : Fintype.card γ ≤ 2^r)
    (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ g, ∀ ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))), ∀ fam,
      Leaves.OddFamL (Js g ρ) fam → ∃ i, F (g, i) ρ = fam)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (16*Δ) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) F query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) F query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) F query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (Js g ρ) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => Js g ρ) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, K, h, κ, hkd, hκ, rest⟩ := h2_top_windowΩ r p K d hk hd hη hΔ hb hn hm hK hK' hnm
    Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ _ rfl F query sat bit
    (tagF (2*k) k (16*Δ) F query sat) (fun i ρ T e => tagSat_ne_zero _ e) Wp hsat
    hwords hinj Js hlink
  refine ⟨ρ, hρ, K, hkd, fun S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨hc, W, Y, T, win, -, t2, t3, hT⟩ := rest S x hx ha hr
  refine ⟨W, T, κ, ⟨Y, h, hc, win⟩, t2, hT, fun G hs Ag v h0 hbot gates Fc inp => ?_⟩
  have hkC : k = kC (6*(r+1)) := hk
  refine assembly_values G hd rfl rfl hη hΔ hs hc win hκ t3 Ag v h0 hbot (fun i s hi e => ?_) inp
  by_cases h0i : G.depth i = 0
  · -- a depth-0 OR has no children and value 0
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have := G.lowerOr e j hj; omega
    rw [h0 i s h0i e, hs0]
    refine Or.inl ⟨1, by ring, by simp, by simp [Boolean], W, ?_, fun v _ _ => ⟨by simp,
      fun r z _ _ => ?_⟩⟩
    · unfold gap; rw [inf_idem]; simp
    · rw [sub_self, mul_zero]; exact TheoremP.Mobius.zeroAt_of_ev (map_zero _)
  · exact Leaves.ors_litC hx Bd t2 (by rw [hkC]; unfold kC; omega) hkC.le (hsatL ρ)
      (hqueryL ρ) hT (gates i s (by omega) hi e)

set_option maxHeartbeats 4000000 in
/-- **`d9_mainS` with `GateLitC`** (`F = stageFamNet`, `Js = aliveFamily ρ ∘ netBase`). -/
theorem d9_mainSC (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {σ₀ ι₀ : Type} [Fintype ι₀] [LinearOrder ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (G₀ : Net p σ₀ ι₀ d) (mk : ι₀ → Finset (E (m+b) m)) (Hb : ι₀ → Finset (Vtx (m+b) m))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : ι₀ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : ι₀ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb x.1 i) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (stageFamNet r G₀ mk Hb x.1 i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (aliveFamily ρ (netBase G₀ mk Hb g)) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => aliveFamily ρ (netBase G₀ mk Hb g)) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) :=
  d9_mainFC r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ
    (fun g ρ => aliveFamily ρ (netBase G₀ mk Hb g)) (fun i ρ => stageFamNet r G₀ mk Hb ρ i)
    (fun g ρ _ fam h => stage_hlink r G₀ mk Hb
      (fun g => (netBase_length G₀ mk Hb g).trans hγ) g ρ fam h) query sat hsatL hqueryL bit Wp hsat
    hwords hinj

set_option maxHeartbeats 8000000 in
/-- **`d9_net` on the alive lists**: a killed OR (`kill j`) has a literal of value 1 and is the
constant 1; a depth-2 OR lists its alive odd children, and its killed odd children (value 0) join
the ordinary side with no entries. -/
theorem d9_netS (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {σ₀ ι₀ : Type} [Fintype ι₀] [LinearOrder ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (G₀ : Net p σ₀ ι₀ d) (mk : ι₀ → Finset (E (m+b) m)) (Hb : ι₀ → Finset (Vtx (m+b) m))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : ι₀ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : ι₀ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb x.1 i) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (stageFamNet r G₀ mk Hb x.1 i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ (Jset : ι → Finset (E (n+b) n)) (Hs : ι → Finset (Vtx (n+b) n))
          (Tl : ι → ι → Finset (E (n+b) n)) (kill : ι → Prop),
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j →
          (∃ g jj, ∃ hjj : jj < (aliveFamily ρ (netBase G₀ mk Hb g)).length,
            (aliveFamily ρ (netBase G₀ mk Hb g))[jj] = Leaves.termOf (Jset j) (Hs j)) ∧
          (Hs j).card < k ∧ (∀ c ∈ s, Literal S x (val0 G c) (Tl j c)) ∧
          (∀ c ∈ s, Tl j c ⊆ Jset j) ∧ (∀ e ∈ Jset j, ∃ c ∈ s, e ∈ Tl j c)) →
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → ∃ c ∈ s, S.ev (val0 G c) = 1) →
        (∀ i s, G.depth i = 2 → G.atGate i = .dis s →
          ∃ g, ∃ ch : ℕ → ι, (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) =
              (range (aliveFamily ρ (netBase G₀ mk Hb g)).length).image ch ∧
            ∀ jj (hjj : jj < (aliveFamily ρ (netBase G₀ mk Hb g)).length),
              (aliveFamily ρ (netBase G₀ mk Hb g))[jj] =
              Leaves.termOf (Jset (NetData.base G (ch jj))) (Hs (NetData.base G (ch jj)))) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, main⟩ := d9_mainSC r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL
    hrow hcol hU hγ G₀ mk Hb query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨K₀, hKD, main⟩ := main
  refine ⟨ρ, hρ, K₀, hKD, fun {σ} S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨W, T, κ, ⟨Z, hh, hc, win⟩, hT0, hF, net⟩ := main S x hx ha hr
  intro ι _ _ G hs Jset Hs Tl kill hbotd hkill hlist Fc inp
  have hkC : k = kC (6*(r+1)) := hk
  have ht : 6*(r+1) = 6*(r+1) := rfl
  have hp2 := (Fact.out : p.Prime).two_le
  -- the bottom value of a list term
  let bot : ι → Poly p σ := fun j =>
    1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x [Leaves.termOf (Jset j) (Hs j)] ^ (p - 1)
  -- choices at depth ≤ 1: a killed OR is the constant 1
  let D1 : ι → Poly p σ := fun j =>
    if 0 < G.depth j ∧ G.depth j ≤ 1 ∧ ∃ s, G.atGate j = .dis s then
      (if kill j then 1 else bot j) else 0
  obtain ⟨B1, v1⟩ := values G D1
  have h01 : ∀ i, G.depth i = 0 → D1 i = 0 := fun i hi => by simp [D1, hi]
  have hD1 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j → B1 j = bot j :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [if_pos ⟨by omega, by omega, s, e⟩, if_neg hk']
  have hD1k : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → B1 j = 1 :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [if_pos ⟨by omega, by omega, s, e⟩, if_pos hk']
  have hbotdeg : ∀ j, (bot j).totalDegree ≤ muC p (6*(r+1)) := fun j => by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (Leaves.pow_degree' _ (Leaves.gP_degree (p := p) k _ _ x _) _).trans ?_
    unfold muC; rw [hkC]
    calc (p - 1) * (2 * kC (6*(r+1))) = 2 * kC (6*(r+1)) * (p - 1) := by ring
      _ ≤ _ := le_rfl
  -- values of depth-0 children are the canonical ones
  have hlit0 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s, B1 c = val0 G c :=
    fun j s h1 e c hc => val0_eq G v1 h01 c (by have := G.lowerOr e c hc; omega)
  -- the fused value at each OR of depth 2
  have choose2 : ∀ i, ∃ y, ∀ s, G.depth i = 2 → G.atGate i = .dis s →
      Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k (query ρ)
        (sat ρ) (fun g => aliveFamily ρ (netBase G₀ mk Hb g)) B1 s y := by
    intro i
    by_cases hi : G.depth i = 2 ∧ ∃ s, G.atGate i = .dis s
    · obtain ⟨h2, s, e⟩ := hi
      obtain ⟨g, ch, hodd, htm⟩ := hlist i s h2 e
      -- an odd child: sign `true`, base an OR of depth 1
      have hoddc : ∀ c ∈ NetData.odd G i, NetData.sign G c = true ∧
          G.depth (NetData.base G c) = 1 ∧ ∃ s', G.atGate (NetData.base G c) = .dis s' := by
        intro c hm
        obtain ⟨hmc, hq, hpos, s', e'⟩ := mem_filter.mp hm
        rw [children_dis G e] at hmc
        have hb1 : G.depth (NetData.base G c) = 1 := by
          have := (NetData.stem_spec G c).lower; dsimp only at this
          have := G.lowerOr e _ hmc; omega
        exact ⟨hq, hb1, s', e'⟩
      have hch : ∀ jj (hj : jj < (aliveFamily ρ (netBase G₀ mk Hb g)).length), B1 (ch jj) =
          Leaves.gP (p := p) k (query ρ) (sat ρ) x [(aliveFamily ρ (netBase G₀ mk Hb g))[jj]] ^
            (p - 1) := by
        intro jj hj
        have hm : ch jj ∈ (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) :=
          hodd ▸ mem_image_of_mem ch (mem_range.2 hj)
        obtain ⟨hm, hnk⟩ := mem_filter.mp hm
        obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
        rw [(NetData.stem_spec G (ch jj)).value B1 v1.neg, hq, hD1 _ s' hb1 e' hnk]
        simp only [NetData.flip, ite_true, bot, htm jj hj]
        ring
      set kO := (NetData.odd G i).filter (fun c => kill (NetData.base G c)) with hkO
      set u' := NetData.rest G i ∪ kO with hu'
      let q' : ι → Finset ι := fun c => if c ∈ kO then ∅ else NetData.expand G c
      have hrest_odd : ∀ c ∈ NetData.rest G i, c ∉ NetData.odd G i := by
        intro c hc hm
        obtain ⟨-, hn⟩ := mem_filter.mp hc
        obtain ⟨-, hq, hor⟩ := mem_filter.mp hm
        exact hn ⟨hq, hor⟩
      have hsmall : ∀ v ∈ T, ∀ c ∈ u', JoinLaw S (aC p (6*(r+1))) (q' c) B1 (B1 c) v := by
        intro v hv c hc
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [if_neg fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq]
          obtain ⟨hjc, hn⟩ := mem_filter.mp hc
          rw [children_dis G e] at hjc
          have hdj : G.depth c ≤ 1 := by have := G.lowerOr e _ hjc; omega
          by_cases hor : NetData.IsOr G (NetData.base G c)
          · have hq : NetData.sign G c = false := Bool.eq_false_iff.mpr fun he => hn ⟨he, hor⟩
            obtain ⟨hpos, s', e'⟩ := hor
            have hb1 : G.depth (NetData.base G c) = 1 := by
              have := (NetData.stem_spec G c).lower; dsimp only at this; omega
            have hex : NetData.expand G c = s' := by
              simp only [NetData.expand, if_pos (show NetData.IsOr G (NetData.base G c) from
                ⟨hpos, s', e'⟩), children_dis G e']
            have hval : B1 c = B1 (NetData.base G c) := by
              rw [(NetData.stem_spec G c).value B1 v1.neg, hq]; rfl
            by_cases hk' : kill (NetData.base G c)
            · obtain ⟨c', hc', h1⟩ := hkill _ s' hb1 e' hk'
              rw [hval, hD1k _ s' hb1 e' hk', hex]
              exact Leaves.joinLaw_one hc' (by rw [hlit0 _ s' hb1 e' c' hc']; exact h1)
            · obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd _ s' hb1 e' hk'
              have hB : B1 c = 1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x
                  [(aliveFamily ρ (netBase G₀ mk Hb g'))[jj]] ^ (p - 1) := by
                rw [hval, hD1 _ s' hb1 e' hk']; simp only [bot, hJ]
              rw [hB, hex]
              exact Leaves.small_bottom hx Bd hT0 hkC.le (hsatL ρ) (hqueryL ρ) hF g' jj hlt
                (Jset (NetData.base G c)) (Hs (NetData.base G c)) (Tl (NetData.base G c)) hJ hHs
                (fun c' hc' => by rw [hlit0 _ s' hb1 e' c' hc']; exact hl c' hc') hsub hcov v hv
          · have hex : NetData.expand G c = {c} := by simp only [NetData.expand, if_neg hor]
            rw [hex]
            exact Leaves.small_single c (deg_one v1 h01 c hdj le_rfl fun h => (hor h).elim).2
        · have hcq : q' c = ∅ := by simp only [q']; rw [if_pos hc]
          obtain ⟨hm, hk'⟩ := mem_filter.mp hc
          obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
          have h0 : B1 c = 0 := by
            rw [(NetData.stem_spec G c).value B1 v1.neg, hq, hD1k _ s' hb1 e' hk']
            simp [NetData.flip]
          rw [hcq, h0]; exact Leaves.joinLaw_zero
      have hwsub : ∀ j, (∃ c ∈ u', j ∈ q' c) → j ∈ NetData.flat G i := by
        rintro j ⟨c, hc, hjc⟩
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [if_neg fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq] at hjc
          simp only [NetData.flat, mem_biUnion]; exact ⟨c, hc, hjc⟩
        · simp only [q', if_pos hc] at hjc; simp at hjc
      obtain ⟨Ao, hAo⟩ := Leaves.gateLit_ord_d9 (x := x) hd ht hη hΔ hc win (query ρ) (sat ρ)
        (fun g => aliveFamily ρ (netBase G₀ mk Hb g)) g ch hch (u := u') (f := B1)
        (q := q') (b := aC p (6*(r+1))) rfl
        (fun j hj => flat_degree v1 h01 i (by omega) e j (hwsub j (by simpa [mem_biUnion] using hj)))
        ((card_le_univ _).trans hs) hsmall le_rfl
      refine ⟨1 - (1 - Leaves.Yp (p := p) k (query ρ) (sat ρ) x
        (aliveFamily ρ (netBase G₀ mk Hb g)) (aliveFamily ρ (netBase G₀ mk Hb g)).length) * (1 - Ao),
        fun s'' h2' e'' => Or.inl ?_⟩
      have hss : s'' = s := Gate.dis.inj (e''.symm.trans e)
      have hsplit : s = (range (aliveFamily ρ (netBase G₀ mk Hb g)).length).image ch ∪ u' := by
        rw [← partition G e, ← hodd, hu', hkO]
        ext c; simp only [mem_union, mem_filter]; tauto
      rw [hss, hsplit]
      convert hAo
    · exact ⟨0, fun s h2 e => (hi ⟨h2, s, e⟩).elim⟩
  choose Y2 hY2 using choose2
  let D2 : ι → Poly p σ := fun j => if G.depth j ≤ 1 then D1 j else Y2 j
  obtain ⟨Ag, v2⟩ := values G D2
  have hsame : ∀ j, G.depth j ≤ 1 → Ag j = B1 j :=
    values_agree G v2 v1 (fun j hj => by simp [D2, hj])
  have vA : Values G Ag Ag := ⟨v2.input, v2.extra, v2.neg, v2.md, fun _ => rfl⟩
  have hA2 : ∀ j s, G.atGate j = .dis s → Ag j = D2 j := fun j s e => v2.dis e
  refine net G hs Ag vA (fun i s h0 e => ?_) (fun i s h1 e => ?_) (fun i s hpos h2 e => ?_) inp
  · rw [hA2 i s e]; simp [D2, D1, h0]
  · rw [hsame i h1, v1.dis e]
    simp only [D1]
    split_ifs
    · simp
    · exact hbotdeg i
    · simp
  · have hch : ∀ j ∈ s, Ag j = B1 j := fun j hj => hsame j (by have := G.lowerOr e j hj; omega)
    by_cases h1 : G.depth i = 1
    · by_cases hk' : kill i
      · obtain ⟨c, hc, h1c⟩ := hkill i s h1 e hk'
        refine Or.inr ⟨by rw [hsame i (by omega), hD1k i s h1 e hk'], c, hc, ?_⟩
        rw [hch c hc, hlit0 i s h1 e c hc]; exact h1c
      · rw [hsame i (by omega), hD1 i s h1 e hk']
        obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd i s h1 e hk'
        refine Or.inl (Or.inl ⟨g', jj, hlt, ?_, Jset i, Hs i, Tl i, hJ, hHs, fun c hc => ?_,
          hsub, hcov⟩)
        · simp only [bot, hJ]
        · rw [hch c hc, hlit0 i s h1 e c hc]; exact hl c hc
    · have h2' : G.depth i = 2 := by omega
      rw [hA2 i s e]
      simp only [D2, if_neg (show ¬ G.depth i ≤ 1 by omega)]
      rcases hY2 i s h2' e with h | ⟨h1', c, hc, he1⟩
      · exact Or.inl (Leaves.GateLit.congr (fun j hj => (hch j hj).symm) h)
      · exact Or.inr ⟨h1', c, hc, by rw [hch c hc]; exact he1⟩

/-! ## The net fixed first, on the alive lists -/

lemma filter_map_list {α β : Type} (f : α → β) (q : β → Bool) (l : List α) :
    (l.map f).filter q = (l.filter (q ∘ f)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q (f a) = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

/-- **`hlist` on the alive lists**: a gate of depth 2 lists its alive odd children in order. -/
lemma netAlive_odd {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) {i : ι} (h2 : G.depth i ≠ 1) :
    ∃ g, ∃ ch : ℕ → ι, (odd G i).filter (fun c => ¬ ¬ Alive ρ (botBase G mk Hb (base G c))) =
        (range (aliveFamily ρ (netBase G mk Hb g)).length).image ch ∧
      ∀ jj (hjj : jj < (aliveFamily ρ (netBase G mk Hb g)).length),
        (aliveFamily ρ (netBase G mk Hb g))[jj] =
        Leaves.termOf (ρ.residual ((children G (base G (ch jj))).biUnion mk))
          (ρ.heavy (Hb (base G (ch jj)))) := by
  set l := ((odd G i).sort (· ≤ ·)).filter (fun c => decide (Alive ρ (botBase G mk Hb (base G c))))
    with hl
  have hL : aliveFamily ρ (netBase G mk Hb i) =
      l.map fun c => Term.pull ρ (botBase G mk Hb (base G c)) := by
    simp only [aliveFamily, netBase, if_neg h2, hl, filter_map_list, List.map_map]
    rfl
  refine ⟨i, fun jj => l.getD jj i, ?_, fun jj hjj => ?_⟩
  · rw [hL, List.length_map]
    ext c
    simp only [mem_image, mem_range, mem_filter, not_not]
    constructor
    · rintro ⟨hc, hal⟩
      have hcl : c ∈ l := List.mem_filter.2 ⟨(Finset.mem_sort _).2 hc, by simpa using hal⟩
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hcl
      exact ⟨jj, hjj, List.getD_eq_getElem _ _ hjj⟩
    · rintro ⟨jj, hjj, rfl⟩
      rw [List.getD_eq_getElem _ _ hjj]
      have hm := List.mem_filter.1 (List.getElem_mem hjj)
      exact ⟨(Finset.mem_sort _).1 hm.1, by simpa using hm.2⟩
  · have hjj' : jj < l.length := by rw [hL, List.length_map] at hjj; exact hjj
    simp only [hL, List.getElem_map, List.getD_eq_getElem _ _ hjj']
    rw [← botTerm_pull]; rfl

lemma netAlive_bot {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) {g : ι} (h1 : G.depth g = 1)
    (hal : Alive ρ (botBase G mk Hb g)) :
    aliveFamily ρ (netBase G mk Hb g) = [botTerm G mk Hb ρ g] := by
  simp only [netBase, if_pos h1, aliveFamily_single ρ _ hal, botTerm_pull]

set_option maxHeartbeats 8000000 in
/-- **`d9_final` on the alive lists** (`d9_netS`): the literal reading `hlit` is literal-or-constant
(a literal with an edge in `ρ.fixed` is the constant 1); killed ORs are the constant 1. -/
theorem d9_finalS (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {σ ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d) (hs : Fintype.card ι ≤ 2^r)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))
    (𝒰 : Finset (Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin ((d9m r p d K)+(d9b r p d)))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin (d9m r p d K))),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^((d9k r)+1))
    -- the circuit, fixed before the restriction: its literal marks and heavy sets on the M-board
    (mk : ι → Finset (E ((d9m r p d K)+(d9b r p d)) (d9m r p d K))) (Hb : ι → Finset (Vtx ((d9m r p d K)+(d9b r p d)) (d9m r p d K)))
    (hHb : ∀ j, (Hb j).card < 2^20 * (6*(r+1)))
    (query : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → Term ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (sat : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * (d9k r))
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * (d9k r))
    -- H3: the word data
    (bit : ι × Fin (5 * 2^r + 2) → Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)) → E ((d9n r p d)+(d9b r p d)) (d9n r p d) →
      Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d)) ((d9n r p d)+(d9b r p d)) (d9n r p d) j (2*(d9n r p d))
      ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)), x.1 ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G mk Hb x.1 i) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (stageFamNet r G mk Hb x.1 i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G mk Hb ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G mk Hb ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G mk Hb ρ i)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G mk Hb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G mk Hb ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G mk Hb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamNet r G mk Hb ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G mk Hb ρ i) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G mk Hb ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G mk Hb ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G mk Hb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) ∧
      ∀ (S : System p σ (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → σ),
      EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
      (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
        (Disjoint ρ.fixed (mk c) → Literal S x (val0 G c) (ρ.residual (mk c))) ∧
        (¬ Disjoint ρ.fixed (mk c) → S.ev (val0 G c) = 1)) →
      ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc := by
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_netS r p K d rfl hd rfl rfl rfl rfl rfl hK hK'
    (d9_nm r p d K hK) Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hs G mk Hb query sat hsatL hqueryL bit Wp
    hsat hwords hinj
  refine ⟨ρ, hρ, K₀, hKD, fun S x hx ha hr hlit Fc inp => ?_⟩
  refine main S x hx ha hr G hs (fun j => ρ.residual ((children G j).biUnion mk))
    (fun j => ρ.heavy (Hb j)) (fun _ c => ρ.residual (mk c))
    (fun j => ¬ Alive ρ (botBase G mk Hb j)) (fun j s h1 e hal => ?_) (fun j s h1 e hk => ?_)
    (fun i s h2 e => by convert netAlive_odd G mk Hb ρ (i := i) (by rw [h2]; decide)) inp
  · rw [not_not] at hal
    have hdis : Disjoint ρ.fixed ((children G j).biUnion mk) := (alive_termOf_iff ρ _ _).1 hal
    have hb := netAlive_bot G mk Hb ρ h1 hal
    have hb0 : (aliveFamily ρ (netBase G mk Hb j))[0]'(by rw [hb]; simp) =
        Leaves.termOf (ρ.residual ((children G j).biUnion mk)) (ρ.heavy (Hb j)) := by
      simp only [hb, List.getElem_singleton, botTerm]
    rw [children_dis G e] at hdis hb0 ⊢
    refine ⟨⟨j, 0, by rw [hb]; simp, hb0⟩,
      (ρ.heavy_le _).trans_lt (hHb j),
      fun c hc => (hlit j s h1 e c hc).1 (disjoint_of_subset_right (subset_biUnion_of_mem mk hc) hdis),
      fun c hc y hy => ?_, fun y hy => ?_⟩
    · unfold Restriction.residual at hy ⊢
      rw [Finset.mem_preimage] at hy ⊢
      exact Finset.mem_biUnion.2 ⟨c, hc, hy⟩
    · unfold Restriction.residual at hy
      rw [Finset.mem_preimage, Finset.mem_biUnion] at hy
      obtain ⟨c, hc, hy⟩ := hy
      refine ⟨c, hc, ?_⟩
      unfold Restriction.residual
      rw [Finset.mem_preimage]; exact hy
  · have hnd : ¬ Disjoint ρ.fixed ((children G j).biUnion mk) := fun h =>
      hk ((alive_termOf_iff ρ _ _).2 h)
    rw [children_dis G e] at hnd
    obtain ⟨c, hc, hcd⟩ : ∃ c ∈ s, ¬ Disjoint ρ.fixed (mk c) := by
      by_contra hno
      push Not at hno
      exact hnd ((disjoint_biUnion_right _ _ _).2 hno)
    exact ⟨c, hc, (hlit j s h1 e c hc).2 hcd⟩

open TheoremP.Light TheoremP.Light.Classes in
set_option maxHeartbeats 8000000 in
/-- **`d9_php` on the alive lists, from original-board `Lt₀`** (`d9_finalS`, `orig_inputs`). -/
theorem d9_phpS (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    (mkO : ι → Finset (E (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)))) :
    ∃ H U V, Restricts (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))) (univ : Finset (Fin (2*(d9m r p d K)))) (d9m r p d K) H U V ∧
    ∃ (eU : Fin ((d9m r p d K)+(d9b r p d)) ↪ Fin (2*(d9m r p d K)+(d9b r p d))) (eV : Fin (d9m r p d K) ↪ Fin (2*(d9m r p d K))),
      ∀ (Gt₀ Lt₀ : ι → Finset (Fin (2*(d9m r p d K)+(d9b r p d)) × Fin (2*(d9m r p d K))))
    (hL₀ : ∀ i, (Lt₀ i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow₀ : ∀ i x, ((TheoremP.Light.nbr (Lt₀ i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol₀ : ∀ i y, ((TheoremP.Light.nbc (Lt₀ i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (query : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → Term ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (sat : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * (d9k r))
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * (d9k r))
    -- H3: the word data
    (bit : ι × Fin (5 * 2^r + 2) → Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)) → E ((d9n r p d)+(d9b r p d)) (d9n r p d) →
      Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d)) ((d9n r p d)+(d9b r p d)) (d9n r p d) j (2*(d9n r p d))
      ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)), x.1 ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))) →
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) x.1 i) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) x.1 i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamNet r G (mkR eU eV mkO) (HbR G mkO H eU eV) ρ i) query sat) x))),
      (∀ K₀, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) → ∀ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))),
        ∃ (S : System p (P × Q) (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → P × Q),
          EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K₀+s)) ∧ (∀ s, S.R s = R (ZMod p) (K₀+s)) ∧
          (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
            (Disjoint ρ.fixed ((mkR eU eV mkO) c) → Literal S x (val0 G c) (ρ.residual ((mkR eU eV mkO) c))) ∧
            (¬ Disjoint ρ.fixed ((mkR eU eV mkO) c) → S.ev (val0 G c) = 1)) ∧ RowLaws S) →
      ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F := by
  obtain ⟨-, -, -, -, -, -, -, -, hbn⟩ := window_numbers p (r := r) (t := 6*(r+1)) hd rfl rfl rfl
    rfl rfl
  have hb1 : 1 ≤ (d9b r p d) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hnm := d9_nm r p d K hK
  have hbM : (d9b r p d) ≤ (d9m r p d K) := hbn.trans hnm
  have hM : 0 < (d9m r p d K) := lt_of_lt_of_le hb1 hbM
  obtain ⟨H, U, V, hr, eU, eV, -, -, -, -, hJ0⟩ := first_matching_fin (F := forbO G mkO)
    (I := univ.filter fun j => G.depth j = 1) (X := (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))))
    (Y := (univ : Finset (Fin (2*(d9m r p d K))))) (r := r) rfl
    ((card_le_univ _).trans (by simpa using hs)) hM hbM (by simp) (by simp)
  refine ⟨H, U, V, hr, eU, eV, ?_⟩
  intro Gt₀ Lt₀ hL₀ hrow₀ hcol₀ query sat hsatL hqueryL bit Wp hsat hwords hinj realize F hF
  obtain ⟨hL, hrow, hcol, hU⟩ := orig_inputs (k := d9k r) eU eV Gt₀ Lt₀ hL₀ hrow₀ hcol₀ hs
  have hJ : ∀ i ∈ unhit G mkO H, (JtR G eU eV mkO i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K) := by
    intro i hi
    simp only [unhit, mem_filter, mem_univ, true_and] at hi
    rw [JtR_eq]
    exact hJ0 i (by simp [hi.1]) hi.2
  have hHb : ∀ j, (HbR G mkO H eU eV j).card < 2^20 * (6*(r+1)) := by
    intro j
    unfold HbR
    split_ifs with hj
    · exact denseV_card hM (by omega) _ (hJ j hj)
    · simp
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_finalS r p K d hd hK hK' G hs (unhit G mkO H) (CtR G mkO H eU eV)
    _ _ ((card_le_univ _).trans hs) (CtR_card _ _ _ _ _ hJ) (fun i _ => hL i) (fun i _ x _ => by exact_mod_cast hrow i x)
    (fun i _ y _ => by exact_mod_cast hcol i y) hU (mkR eU eV mkO) (HbR G mkO H eU eV) hHb
    query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨S, x, hx, ha, hr', hlit, row⟩ := realize K₀ hKD ρ hρ
  exact main S x hx ha hr' hlit (fun C hC => row.input C (hF hC))


end TheoremP.Mobius.Stage
