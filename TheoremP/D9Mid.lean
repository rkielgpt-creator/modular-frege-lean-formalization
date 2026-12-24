module

public import TheoremP.D9Size
public import TheoremP.D9GateMid

@[expose] public section

/-!
# `H2mid` from the decoder's family (port item 2)

`H2mid` (`D9GateMid.lean`, companion reader) asks `X_{T'} ≡ 0` at level `2|T'|` for **every**
member `T'` of `globalFamily T U k fam` over the seeds `T ∈ mid k`, `U ⊆ T`.  The tail step
(`controlled_tail`) gives it only for members with `2|T'| ≤ D` (its budget,
`65536·D ≤ p^a`): the members of `globalFamily` are not bounded in size (they are
`P ∪ B′` over the whole path), and no weight bound covers all sizes up to `n`.

`h2midLe_of_weight` delivers the size-capped form `H2midLe … D`.  It is enough for the
consumers: at a cut, only supports of nonzero weight are asked, and those have size at most
the degree at the cut (`k + block height`, `cut_degree`), as in `tails_of_supports_le`.
So with `D ≥ 2(k + H)` the companion's `c_large` chain can take `H2midLe` in place of
`H2mid` by routing its `Tails` through `tails_of_supports_le`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- `H2mid` capped at size `D/2`. -/
def H2midLe {m n p : ℕ} [Fact p.Prime] {σ : Type} (S : System p σ (Alg (ZMod p) m n))
    (x : E m n → σ) (v : Alg (ZMod p) m n) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fam : List (Term m n)) (D : ℕ) : Prop :=
  ∀ T ∈ Leaves.mid k, ∀ U ⊆ T, ∀ T' ∈ globalFamily T U k fam query sat, 2 * T'.card ≤ D →
    ZeroAt S v (2 * T'.card) (MvPolynomial.rename x (Mobius.mon (K := ZMod p) T'))

/-- The decoder's family for `H2mid`: every seed of `mid k` and subset. -/
def midFamily (n b k : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  (smallIdx n b (2*k)).biUnion fun i => globalFamily i.1 i.2 k fam query sat

/-- **`H2midLe` from the decoder's weight bound** (through `controlled_tail`). -/
theorem h2midLe_of_weight (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {k : ℕ}
    {fam : List (Term (n+b) n)} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum (midFamily n b k fam query sat) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧ ∀ v ∈ T, H2midLe S x v k query sat fam D := by
  set F := (midFamily n b k fam query sat).filter fun X => 2 * X.card ≤ D
  have hF : ∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨hX, hle⟩ := mem_filter.mp hX
    obtain ⟨i, _, hX⟩ := mem_biUnion.mp hX
    exact ⟨(mem_globalFamily hX).1, hle⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn F hF
    ((weightSum_filter_le _ (fun X => 2 * X.card ≤ D)).trans hw)
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  refine ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv T0 hT0 U hU T' hT' hle => hT v hv T' ?_⟩
  have hT0' : IsMatching T0 ∧ T0.card < 2 * k := by
    simpa only [Leaves.mid, mem_filter, mem_univ, true_and] using hT0
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨T0, U⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hT0'⟩, mem_powerset.mpr hU⟩, hT'⟩, hle⟩

/-- **The decoder's weight bound on `midFamily`** (as `assembly_H2`, seed threshold `2k`,
cut `k`, a list of terms per restriction; H-size free by `matching_card_le`). -/
theorem assembly_mid {m n b : ℕ} {γ : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (k : ℕ)
    (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n))
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ x, x.1 ∈ Ω → CState.Inv n' (s₀ x).slots.length (s₀ x))
    (N₂ L : ℕ) {A Q : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096) (hQ : 1 ≤ Q)
    (enc : ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ i ∈ smallIdx n b (2*k), ∀ j, Set.InjOn (enc j)
      ↑((Ω.sigma fun ρ => (globalFamily i.1 i.2 k (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)))
    (hlayer : ∀ i ∈ smallIdx n b (2*k), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (globalFamily i.1 i.2 k (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)),
      (enc j y).2 ∈ Deferred.words j N₂ L ∧ (s₀ y.1).slots.length = wordA (enc j y).2 ∧
        (enc j y).1 ∈ layer (m+b) m (m-n+wordα (enc j y).2))
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    (hsmall : ((smallIdx n b (2*k)).card : ℝ) * (Q * (640 * (1/4)^k)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum (midFamily n b k (fam ρ) (query ρ) (sat ρ)) ≤ 1/100 := by
  have hF0 : (0:ℝ) < n'/3 := by linarith
  have code : ∀ i ∈ smallIdx n b (2*k), ∀ j, DecoderCode m n b Ω
      (fun ρ => globalFamily i.1 i.2 k (fam ρ) (query ρ) (sat ρ)) (n'/3) A Q j := by
    intro i hi j
    exact
      { δ := List β
        fict := fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)
        a := fun x => (s₀ x).slots.length
        hfict := fun x hx => cstate_fict (by linarith) _ (s₀ x)
          (hInv x (mem_sigma.mp hx).1)
        W := Word j N₂ L
        words := Deferred.words j N₂ L
        wa := wordA
        α := wordα
        enc := enc j
        hinj := hinj i hi j
        hw := hlayer i hi j
        hweight := words_hweight (by exact_mod_cast hn0) hA0 hAx (by linarith) hN hL hQ }
  obtain ⟨ρ, hρ, hw, -⟩ := decoder_global (m := m) Ω hΩ (smallIdx n b (2*k)) (fun _ i => i.1)
    (fun _ i => i.2) (fun ρ _ => fam ρ) (fun ρ _ => query ρ) (fun ρ _ => sat ρ) k n
    (fun _ _ _ _ T hT => (matching_card_le (mem_globalFamily hT).1).trans (Nat.le_add_left _ _))
    hF0 (by linarith) hb hn hA0 hA hLy code hsmall
  exact ⟨ρ, hρ, hw⟩

end TheoremP.Mobius.Stage
