module

public import TheoremP.D9OrdinaryLit

@[expose] public section

/-!
# Net bookkeeping for `d9_main`: every gate's value from the circuit's term data

Prior art checked (22 Dec, 23:45 UTC): `d9_main` (`D9Main`) takes, for each net, its values `Ag`
(`Values G Ag Ag`), `h0`, `hbot` and per-OR `GateLit` data as hypotheses; `D9OrdinaryLit`
(constant seat, PR 905) gives the ordinary side (`gateLit_ord_d9`) and the small laws of the
ordinary children (`small_of`) from a flattened family.  The old port's `NetLow.make_low` chose
each OR's value (`chooseGate`: first values at depth `≤ 1`, the fused value from `choose_two` at
depth 2) and its flattening is `NetNames.odd`/`rest`/`expand`/`flat` with `NetDegree.flat_degree`.
Nothing does this for the literal port.  This file does; other seats' files are untouched.

* `values_agree0`, `val0`: values at depth `0` do not depend on the OR choices; `val0 G` is the
  canonical one (the literals of the bottom ORs are stated on it).
* `JoinLaw.congr`, `GateLit.congr`: the data only reads the children's values.
* `d9_net`: `d9_main` with `Values`, `h0`, `hbot` and `GateLit` discharged from the circuit's
  term data: each OR of depth 1 is the bottom OR of a list term `termOf (Jset j) (Hs j)` with its
  literals (`hbotd`; value `1 − gP[J]^{p−1}`), and each OR of depth 2 lists its odd children
  (negated bottom ORs, `NetNames.odd`) in the order of one list (`hlist`).  The value at a depth-2
  OR is the fused `1 − (1 − Y_F)(1 − Ao)` with `Ao` from `gateLit_ord_d9` on the flattening
  `rest`/`expand`/`flat` (child kinds, `hw = rfl`, `flat_degree`, `|flat| ≤ |ι| ≤ 2^r`) and the
  small laws from `small_of`, as `make_low`'s `chooseGate` did.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded
variable {p d : ℕ} {σ ι : Type} (G : Net p σ ι d) [Fact p.Prime]

/-- Values at depth `0` depend only on the choices at depth `0`. -/
lemma values_agree0 {D D' B B' : ι → Poly p σ} (v : Values G D B) (v' : Values G D' B')
    (hh : ∀ i, G.depth i = 0 → D i = D' i) (i : ι) (hi : G.depth i = 0) : B i = B' i := by
  induction i using (measure G.rank).wf.induction with
  | h i ih =>
    cases h : G.atGate i with
    | input _ => rw [v.input h, v'.input h]
    | extra _ => rw [v.extra h, v'.extra h]
    | dis _ => rw [v.dis h, v'.dis h, hh i hi]
    | neg j =>
      rw [v.neg h, v'.neg h, ih j (G.before (by rw [h]; exact rfl))
        (Nat.eq_zero_of_le_zero ((G.lowerNeg h).trans hi.le))]
    | md a s =>
      have e : s.map B = s.map B' := Multiset.map_congr rfl fun j hj => by
        have := G.lowerMod h j hj; omega
      rw [v.md h, v'.md h, modPoly, modPoly, e]

/-- The canonical values at depth `0` (all OR choices `0`). -/
def val0 : ι → Poly p σ := (values G (fun _ => 0)).choose

lemma val0_eq {D B : ι → Poly p σ} (v : Values G D B) (h0 : ∀ i, G.depth i = 0 → D i = 0)
    (i : ι) (hi : G.depth i = 0) : B i = val0 G i :=
  values_agree0 G v (values G (fun _ => 0)).choose_spec h0 i hi

end TheoremP.Mobius.NetData

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.Graded.LocalGate
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

theorem JoinLaw.congr {ι : Type} {Δ : ℕ} {s : Finset ι} {A A' : ι → Poly p σ} {y : Poly p σ}
    {v : Alg (ZMod p) m n} (he : ∀ j ∈ s, A j = A' j) (h : JoinLaw S Δ s A y v) :
    JoinLaw S Δ s A' y v :=
  ⟨fun j hj => by rw [← he j hj]; exact h.upper j hj,
    fun r z hz hk => h.least r z hz fun j hj => by rw [he j hj]; exact hk j hj⟩

theorem GateLit.congr {W T : Submodule (ZMod p) (Alg (ZMod p) m n)} {t Tc k : ℕ}
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    {γ ι : Type} {Js : γ → List (Term m n)} {A A' : ι → Poly p σ} {s : Finset ι} {y : Poly p σ}
    (he : ∀ j ∈ s, A j = A' j) (h : GateLit S x W T t Tc k query sat Js A s y) :
    GateLit S x W T t Tc k query sat Js A' s y := by
  rcases h with ⟨g, j, hj, hy, Jset, Hs, Tl, hJ, hHs, hl, hsub, hcov⟩ |
    ⟨g, s₁, u, ch, Ao, hsu, hs₁, hch, hy, dA, bA, C, hC, hord⟩
  · exact Or.inl ⟨g, j, hj, hy, Jset, Hs, Tl, hJ, hHs, fun c hc => he c hc ▸ hl c hc, hsub, hcov⟩
  · refine Or.inr ⟨g, s₁, u, ch, Ao, hsu, hs₁, fun j hj => ?_, hy, dA, bA, C, hC,
      fun v hv hvC => JoinLaw.congr (fun i hi => he i (hsu ▸ mem_union_right _ hi)) (hord v hv hvC)⟩
    rw [← he (ch j) (hsu ▸ mem_union_left _ (hs₁ ▸ mem_image_of_mem ch (mem_range.2 hj)))]
    exact hch j hj

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {m n b : ℕ}

set_option maxHeartbeats 8000000 in
/-- **`d9_main` with the net bookkeeping done.**  As `d9_main`, but for each net the values, `h0`,
`hbot` and the `GateLit` data are built from the circuit's term data: `tm j` names the list term
of each OR of depth 1 (`hbotd`: it is `termOf (Jset j) (Hs j)` with `|Hs j| < k`, its children's
canonical values are literals `Tl j c` inside `Jset j` covering it), and each OR of depth 2 lists
its odd children in the order of one list `Js g ρ` (`hlist`).

Remaining hypotheses: `hsat`, `hwords`, `hinj` (`EdgeBase` + `HSound`); the circuit data
`hIs hJ hL hrow hcol hU`; per net `hbotd`, `hlist` and `inp` (`Board` from the levels); and the
parameter choices of `d9_main` (`d9_final` fixes them). -/
theorem d9_net (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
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
    (hM : ∀ g ρ, (Js g ρ).length ≤ 2^r)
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
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (FD r Js i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (FD r Js i x.1) (supWit (2*k) k (16*Δ) (FD r Js i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (FD r Js i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x).slots.length
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagD r (2*k) k (16*Δ) Js query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*k) k (16*Δ) Js query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*k) k (16*Δ) Js query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (FD r Js i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x).slots.length
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ (Jset : ι → Finset (E (n+b) n)) (Hs : ι → Finset (Vtx (n+b) n))
          (Tl : ι → ι → Finset (E (n+b) n)),
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s →
          (∃ g jj, ∃ hjj : jj < (Js g ρ).length,
            (Js g ρ)[jj] = Leaves.termOf (Jset j) (Hs j)) ∧
          (Hs j).card < k ∧ (∀ c ∈ s, Literal S x (val0 G c) (Tl j c)) ∧
          (∀ c ∈ s, Tl j c ⊆ Jset j) ∧ (∀ e ∈ Jset j, ∃ c ∈ s, e ∈ Tl j c)) →
        (∀ i s, G.depth i = 2 → G.atGate i = .dis s →
          ∃ g, ∃ ch : ℕ → ι, NetData.odd G i = (range (Js g ρ).length).image ch ∧
            ∀ jj (hjj : jj < (Js g ρ).length), (Js g ρ)[jj] =
              Leaves.termOf (Jset (NetData.base G (ch jj))) (Hs (NetData.base G (ch jj)))) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, main⟩ := d9_main r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL
    hrow hcol hU hγ Js hM query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨K₀, hKD, main⟩ := main
  refine ⟨ρ, hρ, K₀, hKD, fun {σ} S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨W, T, κ, ⟨Z, hh, hc, win⟩, hT0, hF, net⟩ := main S x hx ha hr
  intro ι _ _ G hs Jset Hs Tl hbotd hlist Fc inp
  have hkC : k = kC (6*(r+1)) := hk
  have ht : 6*(r+1) = 6*(r+1) := rfl
  have hp2 := (Fact.out : p.Prime).two_le
  -- the bottom value of a list term
  let bot : ι → Poly p σ := fun j =>
    1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x [Leaves.termOf (Jset j) (Hs j)] ^ (p - 1)
  -- choices at depth ≤ 1
  let D1 : ι → Poly p σ := fun j =>
    if 0 < G.depth j ∧ G.depth j ≤ 1 ∧ ∃ s, G.atGate j = .dis s then bot j else 0
  obtain ⟨B1, v1⟩ := values G D1
  have h01 : ∀ i, G.depth i = 0 → D1 i = 0 := fun i hi => by simp [D1, hi]
  have hD1 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → B1 j = bot j := fun j s h1 e => by
    rw [v1.dis e]; simp only [D1]; rw [if_pos ⟨by omega, by omega, s, e⟩]
  have hbotdeg : ∀ j, (bot j).totalDegree ≤ muC p (6*(r+1)) := fun j => by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (Leaves.pow_degree' _ (Leaves.gP_degree (p := p) k _ _ x _) _).trans ?_
    unfold muC; rw [hkC]
    calc (p - 1) * (2 * kC (6*(r+1))) = 2 * kC (6*(r+1)) * (p - 1) := by ring
      _ ≤ _ := le_rfl
  have hbotB : ∀ j, Boolean (bot j) := fun j => bool_neg (Leaves.bool_pow' _)
  -- values of depth-0 children are the canonical ones
  have hlit0 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s, B1 c = val0 G c :=
    fun j s h1 e c hc => val0_eq G v1 h01 c (by have := G.lowerOr e c hc; omega)
  -- the fused value at each OR of depth 2
  have choose2 : ∀ i, ∃ y, ∀ s, G.depth i = 2 → G.atGate i = .dis s →
      Leaves.GateLit S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k (query ρ) (sat ρ)
        (fun g => Js g ρ) B1 s y := by
    intro i
    by_cases hi : G.depth i = 2 ∧ ∃ s, G.atGate i = .dis s
    · obtain ⟨h2, s, e⟩ := hi
      obtain ⟨g, ch, hodd, htm⟩ := hlist i s h2 e
      have hch : ∀ jj (hj : jj < (Js g ρ).length), B1 (ch jj) =
          Leaves.gP (p := p) k (query ρ) (sat ρ) x [(Js g ρ)[jj]] ^ (p - 1) := by
        intro jj hj
        have hm : ch jj ∈ NetData.odd G i := hodd ▸ mem_image_of_mem ch (mem_range.2 hj)
        obtain ⟨hmc, hq, hpos, s', e'⟩ := mem_filter.mp hm
        rw [children_dis G e] at hmc
        have hdj : G.depth (ch jj) ≤ 1 := by have := G.lowerOr e _ hmc; omega
        have hb1 : G.depth (NetData.base G (ch jj)) = 1 := by
          have := (NetData.stem_spec G (ch jj)).lower; dsimp only at this; omega
        rw [(NetData.stem_spec G (ch jj)).value B1 v1.neg, hq, hD1 _ s' hb1 e']
        simp only [NetData.flip, ite_true, bot, htm jj hj]
        ring
      have hu : ∀ j ∈ NetData.rest G i, (NetData.expand G j = {j} ∧ Boolean (B1 j)) ∨
          (∃ g' jj, ∃ hj : jj < (Js g' ρ).length,
            B1 j = 1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x [(Js g' ρ)[jj]] ^ (p - 1) ∧
            ∃ (Js' : Finset (E (n+b) n)) (Hs' : Finset (Vtx (n+b) n)) (Tl' : ι → Finset (E (n+b) n)),
              (Js g' ρ)[jj] = Leaves.termOf Js' Hs' ∧ Hs'.card < k ∧
              (∀ c ∈ NetData.expand G j, Literal S x (B1 c) (Tl' c)) ∧
              (∀ c ∈ NetData.expand G j, Tl' c ⊆ Js') ∧ (∀ e ∈ Js', ∃ c ∈ NetData.expand G j, e ∈ Tl' c)) := by
        intro j hj
        obtain ⟨hjc, hn⟩ := mem_filter.mp hj
        rw [children_dis G e] at hjc
        have hdj : G.depth j ≤ 1 := by have := G.lowerOr e _ hjc; omega
        by_cases hor : NetData.IsOr G (NetData.base G j)
        · right
          have hq : NetData.sign G j = false := Bool.eq_false_iff.mpr fun he => hn ⟨he, hor⟩
          obtain ⟨hpos, s', e'⟩ := hor
          have hb1 : G.depth (NetData.base G j) = 1 := by have := (NetData.stem_spec G j).lower; dsimp only at this; omega
          obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd _ s' hb1 e'
          have hex : NetData.expand G j = s' := by
            simp only [NetData.expand, if_pos (show NetData.IsOr G (NetData.base G j) from ⟨hpos, s', e'⟩), children_dis G e']
          refine ⟨g', jj, hlt, ?_, Jset (NetData.base G j), Hs (NetData.base G j),
            Tl (NetData.base G j), hJ, hHs, ?_, hex ▸ hsub, hex ▸ hcov⟩
          · rw [(NetData.stem_spec G j).value B1 v1.neg, hq, hD1 _ s' hb1 e']
            simp only [NetData.flip, bot, hJ]
            rfl
          · rw [hex]; intro c hc; rw [hlit0 _ s' hb1 e' c hc]; exact hl c hc
        · left
          refine ⟨by simp only [NetData.expand, if_neg hor], ?_⟩
          exact (deg_one v1 h01 j hdj le_rfl fun h => (hor h).elim).2
      obtain ⟨Ao, hAo⟩ := Leaves.gateLit_ord_d9 (x := x) hd ht hη hΔ hc win (query ρ) (sat ρ)
        (fun g => Js g ρ) g ch hch (u := NetData.rest G i) (f := B1) (w := NetData.flat G i) (q := NetData.expand G)
        (b := aC p (6*(r+1))) rfl (flat_degree v1 h01 i (by omega) e)
        ((card_le_univ _).trans hs)
        (Leaves.small_of hx Bd hT0 hkC.le (hsatL ρ) (hqueryL ρ) hF hu) le_rfl
      refine ⟨1 - (1 - Leaves.Yp (p := p) k (query ρ) (sat ρ) x (Js g ρ) (Js g ρ).length) * (1 - Ao),
        fun s'' h2' e'' => ?_⟩
      have hss : s'' = s := Gate.dis.inj (e''.symm.trans e)
      rw [hss, ← partition G e, hodd]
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
    · exact hbotdeg i
    · simp
  · have hch : ∀ j ∈ s, Ag j = B1 j := fun j hj => hsame j (by have := G.lowerOr e j hj; omega)
    by_cases h1 : G.depth i = 1
    · rw [hsame i (by omega), hD1 i s h1 e]
      obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd i s h1 e
      refine Or.inl ⟨g', jj, hlt, ?_, Jset i, Hs i, Tl i, hJ, hHs, fun c hc => ?_,
        hsub, hcov⟩
      · simp only [bot, hJ]
      · rw [hch c hc, hlit0 i s h1 e c hc]; exact hl c hc
    · have h2' : G.depth i = 2 := by omega
      rw [hA2 i s e]
      simp only [D2, if_neg (show ¬ G.depth i ≤ 1 by omega)]
      exact Leaves.GateLit.congr (fun j hj => (hch j hj).symm) (hY2 i s h2' e)


/-! ## The parameters at the text's values (MT l. 12, `window_numbers`) -/

/-- `k = 2^20·t`, `t = 6(r+1)`. -/
abbrev d9k (r : ℕ) : ℕ := 2^20 * (6*(r+1))
/-- `η = LC·R^(d−2)`. -/
abbrev d9η (r p d : ℕ) : ℕ := LC p * (rate p (6*(r+1)))^(d-2)
/-- `Δ = LC·R^(d−1)`. -/
abbrev d9Δ (r p d : ℕ) : ℕ := LC p * (rate p (6*(r+1)))^(d-1)
/-- `b = p^⌈log_p(2^30(d+1)Δ)⌉`. -/
abbrev d9b (r p d : ℕ) : ℕ := p ^ Nat.clog p (2^30*(d+1)*d9Δ r p d)
/-- `n = 2(16384·b·η²)²`. -/
abbrev d9n (r p d : ℕ) : ℕ := 2*(16384*d9b r p d*(d9η r p d)^2)^2
/-- `m = K·t·n`. -/
abbrev d9m (r p d K : ℕ) : ℕ := K * (6*(r+1)) * d9n r p d

lemma d9_nm (r p d K : ℕ) (hK : 2^162 ≤ K) : d9n r p d ≤ d9m r p d K := by
  unfold d9m
  calc d9n r p d = 1 * 1 * d9n r p d := by ring
    _ ≤ K * (6*(r+1)) * d9n r p d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans Nat.one_le_two_pow hK) (by omega))

/-! ## The net fixed first (as `NetPHP.functional_net`): lists and terms from the circuit -/

/-- The D9 term of an OR `j` of the circuit at `ρ`: forbidden set = the residual of the union of
its children's marks (`Jset`), dense set = `ρ.heavy (Hb j)` (`Hs`). -/
def botTerm {p d m b n : ℕ} {σ ι : Type} (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n) (j : ι) : Term (n+b) n :=
  Leaves.termOf (ρ.residual ((children G j).biUnion mk)) (ρ.heavy (Hb j))

/-- The odd lists of the circuit: an OR of depth 1 lists its own term; any other gate lists the
terms of its odd children's bases, in the order of `ι`. -/
def netLists {p d m b : ℕ} (n : ℕ) {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) :
    ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n) := fun g ρ =>
  if G.depth g = 1 then [botTerm G mk Hb ρ g]
  else ((odd G g).sort (· ≤ ·)).map fun c => botTerm G mk Hb ρ (base G c)

lemma netLists_length {p d m b n : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) (g : ι) : (netLists n G mk Hb g ρ).length ≤ Fintype.card ι := by
  unfold netLists
  split_ifs
  · simp only [List.length_singleton]
    exact Fintype.card_pos_iff.2 ⟨g⟩
  · rw [List.length_map, Finset.length_sort]; exact card_le_univ _

lemma netLists_bot {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) {g : ι} (h1 : G.depth g = 1) :
    netLists n G mk Hb g ρ = [botTerm G mk Hb ρ g] := by
  simp only [netLists, if_pos h1]

/-- **`hlist` for `netLists`**: a gate of depth 2 lists its odd children in sorted order. -/
lemma netLists_odd {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) {i : ι} (h2 : G.depth i ≠ 1) :
    ∃ g, ∃ ch : ℕ → ι, odd G i = (range (netLists n G mk Hb g ρ).length).image ch ∧
      ∀ jj (hjj : jj < (netLists n G mk Hb g ρ).length), (netLists n G mk Hb g ρ)[jj] =
        Leaves.termOf (ρ.residual ((children G (base G (ch jj))).biUnion mk))
          (ρ.heavy (Hb (base G (ch jj)))) := by
  set l := (odd G i).sort (· ≤ ·) with hl
  have hL : netLists n G mk Hb i ρ = l.map fun c => botTerm G mk Hb ρ (base G c) := by
    simp only [netLists, if_neg h2, hl]
  refine ⟨i, fun jj => l.getD jj i, ?_, fun jj hjj => ?_⟩
  · rw [hL, List.length_map]
    ext c
    simp only [mem_image, mem_range]
    constructor
    · intro hc
      have hcl : c ∈ l := (Finset.mem_sort _).2 hc
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hcl
      exact ⟨jj, hjj, List.getD_eq_getElem _ _ hjj⟩
    · rintro ⟨jj, hjj, rfl⟩
      rw [List.getD_eq_getElem _ _ hjj]
      exact (Finset.mem_sort _).1 (List.getElem_mem hjj)
  · have hjj' : jj < l.length := by rw [hL, List.length_map] at hjj; exact hjj
    simp only [hL, List.getElem_map, List.getD_eq_getElem _ _ hjj', botTerm]

set_option maxHeartbeats 8000000 in
/-- **The top statement with the net fixed first, at the text's parameters** (MT l. 12;
`window_numbers`): `t = 6(r+1)`, `k = 2^20 t`, `η = LC·R^(d−2)`, `Δ = LC·R^(d−1)`,
`b = p^⌈log_p 2^30(d+1)Δ⌉`, `n = 2(16384bη²)²`, `m = K t n`.  As `NetPHP.functional_net`, the net
`G` (alphabet `σ`, at most `2^r` gates) is fixed before the restriction; its odd lists are
`netLists` (`hlist` by `netLists_odd`), its D9 terms `botTerm`: forbidden set = the residual of the
union of the children's M-board marks `mk`, dense set = `ρ.heavy (Hb j)` with `|Hb j| < 2^20 t`
(`hHb`; supplier `D9Dense.dense_le`, MS l. 9), so `|Hs| < k` by `heavy_le`.  Per system, the
children of each depth-1 OR must read as literals of their residual marks (`hlit`: `Atoms`/`Reads`
on surviving marks, NetBottom l. 31; together with the A3-50 syntax question, item (4)).

Remaining inputs: `hsat`, `hwords`, `hinj`; the circuit data `hIs hJ hL hrow hcol hU` and `hHb`;
`hsatL`, `hqueryL`; per system `hlit` and `inp`.  Free choices: `p`, `d ≥ 2`, `r`,
`K ∈ [2^162, 2^230]`, the net. -/
theorem d9_final (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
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
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)),
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i x.1) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (FD r (netLists (d9n r p d) G mk Hb) i x.1) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (FD r (netLists (d9n r p d) G mk Hb) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat) x).slots.length
          (s₀U (FD r (netLists (d9n r p d) G mk Hb) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G mk Hb) i ρ)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G mk Hb) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G mk Hb) i ρ)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G mk Hb) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G mk Hb) i ρ)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G mk Hb) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (FD r (netLists (d9n r p d) G mk Hb) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat) x).slots.length
          (s₀U (FD r (netLists (d9n r p d) G mk Hb) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G mk Hb) i) query sat) x))) :
    ∃ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) ∧
      ∀ (S : System p σ (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → σ),
      EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
      (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
        Literal S x (val0 G c) (ρ.residual (mk c))) →
      ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc := by
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_net r p K d rfl hd rfl rfl rfl rfl rfl hK hK' (d9_nm r p d K hK)
    Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hs (netLists (d9n r p d) G mk Hb) (fun g ρ => netLists_length G mk Hb ρ g
      |>.trans hs) query sat hsatL hqueryL bit Wp hsat hwords hinj
  refine ⟨ρ, hρ, K₀, hKD, fun S x hx ha hr hlit Fc inp => ?_⟩
  refine main S x hx ha hr G hs (fun j => ρ.residual ((children G j).biUnion mk))
    (fun j => ρ.heavy (Hb j)) (fun _ c => ρ.residual (mk c)) (fun j s h1 e => ?_)
    (fun i s h2 e => ?_) inp
  · rw [children_dis G e]
    refine ⟨⟨j, 0, by rw [netLists_bot G mk Hb ρ h1]; simp, by
        simp only [netLists_bot G mk Hb ρ h1, List.getElem_singleton, botTerm, children_dis G e]⟩,
      (ρ.heavy_le _).trans_lt (hHb j), hlit j s h1 e, fun c hc y hy => ?_, fun y hy => ?_⟩
    · unfold Restriction.residual at hy ⊢
      rw [Finset.mem_preimage] at hy ⊢
      exact Finset.mem_biUnion.2 ⟨c, hc, hy⟩
    · unfold Restriction.residual at hy
      rw [Finset.mem_preimage, Finset.mem_biUnion] at hy
      obtain ⟨c, hc, hy⟩ := hy
      refine ⟨c, hc, ?_⟩
      unfold Restriction.residual
      rw [Finset.mem_preimage]; exact hy
  · exact netLists_odd G mk Hb ρ (by omega)

end TheoremP.Mobius.Stage
