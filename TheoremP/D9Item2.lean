module

public import TheoremP.D9Global
public import TheoremP.D9Words
public import TheoremP.D9FictState
public import TheoremP.D9DecoderState

@[expose] public section

/-!
# Item 2 assembled: from the decoder's pieces to H2 on `globalFamily` (port item 2)

`assembly_H2` builds the `DecoderCode` of `decoder_global` from the pieces now in Lean and
returns one restriction `ρ ∈ Ω` whose global families (indexed, as in `single_H2`
(`D9Single.lean`), by the small matchings `E'` and the subsets `U ⊆ E'`) weigh `≤ 1/100`.
`hF_of_family` then turns `X_T ≡ 0` on that family (the output of `controlled_tail`,
`TailFinal.lean`) into H2 `hF` in exactly the form `single_H2` consumes.

The pieces:
* **H-fict** from the third seat's `cstate_fict` (`D9DecoderState.lean`): the fictitious
  choices of a pair `x = (ρ, T)` are the transcripts of `CState` from `s₀ x` (one slot
  `(Fr, D₁, D₂)` per pending center: its own free labels, of the opposite side, and its own
  stage's prior union and `C(J)`; initial `used` the labels of `T` and of `E`'s endpoints),
  labels `β`, `F = n′/3`, `a x = |slots|`; hypothesis `CState.Inv` (the third seat's
  `s₀_inv`, `D9TreeSide.lean`).
* **H-words** from `words_hweight` (alphabet `words j N₂ L`).
* **H-layer** as the hypothesis `hlayer`: the word is in the alphabet (its exceptional count
  obeys `256e ≤ j+1`, saturation), it records `a` (`wordA`), and `ρ′` is in the layer (the
  third seat's `two_lists_layer` gives this clause).
* **H-inj** as the hypothesis `hinj` (second seat).
* **H-size** as `hsize` (H3).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Switch.DNF Graded.Tail Deferred ModFrege

variable {m n b : ℕ}

/-- The family index of `single_H2`: small matchings `E'` and subsets `U ⊆ E'`. -/
def smallIdx (n b k : ℕ) : Finset (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) :=
  (univ.filter fun E' : Finset (E (n+b) n) => IsMatching E' ∧ E'.card < k).sigma
    fun E' => E'.powerset

/-- The family of one restriction. -/
def famOf (k : ℕ) (J : Term (n+b) n) (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) (i : Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) :
    Finset (Finset (E (n+b) n)) :=
  globalFamily i.1 i.2 k [J] query sat

/-- **Item 2 assembled**, conditional on H-inj, H-layer, H-size and the tree-side map
(the initial `CState` of each pair with `CState.Inv`). -/
theorem assembly_H2 {γ : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (k kt D : ℕ)
    (J : γ → Term (n+b) n) (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n))
    (hsize : ∀ ρ ∈ Ω, ∀ i ∈ smallIdx n b k, ∀ T ∈ famOf kt (J ρ) (query ρ) (sat ρ) i,
      T.card ≤ kt + D)
    -- the fictitious choices (tree-side map): the third seat's `CState`
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ x, x.1 ∈ Ω → CState.Inv n' (s₀ x).slots.length (s₀ x))
    -- the words
    (N₂ L : ℕ) {A Q : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096) (hQ : 1 ≤ Q)
    -- the code
    (enc : ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ i ∈ smallIdx n b k, ∀ j, Set.InjOn (enc j)
      ↑((Ω.sigma fun ρ => (famOf kt (J ρ) (query ρ) (sat ρ) i).filter fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)))
    (hlayer : ∀ i ∈ smallIdx n b k, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (famOf kt (J ρ) (query ρ) (sat ρ) i).filter fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)),
      (enc j y).2 ∈ Deferred.words j N₂ L ∧ (s₀ y.1).slots.length = wordA (enc j y).2 ∧
        (enc j y).1 ∈ layer (m+b) m (m-n+wordα (enc j y).2))
    -- the board and the averaging
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    (hsmall : ((smallIdx n b k).card : ℝ) * (Q * (640 * (1/4)^kt)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum ((smallIdx n b k).biUnion (famOf kt (J ρ) (query ρ) (sat ρ))) ≤ 1/100 ∧
      ∀ i ∈ smallIdx n b k, ∀ T ∈ famOf kt (J ρ) (query ρ) (sat ρ) i,
        IsMatching T ∧ kt ≤ T.card ∧ T.card ≤ kt + D := by
  have hF0 : (0:ℝ) < n'/3 := by linarith
  have code : ∀ i ∈ smallIdx n b k, ∀ j, DecoderCode m n b Ω
      (fun ρ => globalFamily i.1 i.2 kt [J ρ] (query ρ) (sat ρ)) (n'/3) A Q j := by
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
  exact decoder_global (m := m) Ω hΩ (smallIdx n b k) (fun _ i => i.1) (fun _ i => i.2)
    (fun ρ _ => [J ρ]) (fun ρ _ => query ρ) (fun ρ _ => sat ρ) kt D hsize hF0 (by linarith)
    hb hn hA0 hA hLy code hsmall

/-- **H2 in the form `single_H2` consumes**, from `X_T ≡ 0` on the chosen restriction's
family (the output of `controlled_tail`). -/
theorem hF_of_family {p : ℕ} [Fact p.Prime] {σ : Type}
    {S : Graded.System p σ (Alg (ZMod p) (n+b) n)} {x : E (n+b) n → σ}
    {v : Alg (ZMod p) (n+b) n} {k kt : ℕ} {J : Term (n+b) n}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (h : ∀ T ∈ (smallIdx n b k).biUnion (famOf kt J query sat),
      Graded.ZeroAt S v (2 * T.card) (MvPolynomial.rename x (mon (K := ZMod p) T))) :
    ∀ E' : Finset (E (n+b) n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        Graded.ZeroAt S v (2 * T.card) (MvPolynomial.rename x (mon (K := ZMod p) T)) :=
  fun E' hm hc U hU T hT => h T (mem_biUnion.mpr ⟨⟨E', U⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm, hc⟩, mem_powerset.mpr hU⟩, hT⟩)

end TheoremP.Mobius.Stage
