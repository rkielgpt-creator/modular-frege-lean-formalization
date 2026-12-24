module

public import TheoremP.D9Union
public import TheoremP.D9TreeSide

@[expose] public section

/-!
# The starting state `s₀` over the union family (port item 2)

`s₀` (third seat, `D9TreeSide`) reads the slots off a witness path's log.  Here:

* **Size cap.**  `CState.Inv` needs `|used₀| + a ≤ n′/6`, and `used₀` holds the endpoints of
  the support, so H-fict holds only for supports of size `O(n′)`.  The tails are only needed
  at `2|E′ ∪ T′| ≤ D` (`union_tails`), so the decoder counts `unionFamilyLe D` (the members
  with `2|X| ≤ D`) instead of `unionFamily`: `assembly_family` (any family of matchings of
  size `≥ kt`) and `union_tails_le`.
* **The witness.**  For each pair `(ρ, X)` a witness `(log, used₀)` (`UnionWitness`): the log
  of a cut snapshot of the tree of a seed `E′` whose `allSupports` gives `X = E′ ∪ T′`, and
  `used₀` the centers and the endpoints of `X`.  `s₀U` is `s₀` at that witness.
* `s₀U_inv`: `CState.Inv` from the saturation bounds at the emitted slots, `#centers ≤ |X|`,
  `|used₀| ≤ 3|X|` and `12·D ≤ n′` (so `|used₀| + a ≤ 4|X| ≤ 2D ≤ n′/6`).

**Needed from the tree side** (third seat / companion; not edited here): a snapshot list that
records each cut's `State` with its log (`treeS` keeps only `(P, B)`), so that a witness
exists for every member of `unionFamilyLe`; `#centers ≤ |P|` on a path (each `star w e` puts
its answer in `P`); and the saturation bounds at every emitted slot.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- **Item 2 for any family of matchings of size `≥ kt`** (one family, `Q = 1`). -/
theorem assembly_family {m n b : ℕ} {γ : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (kt : ℕ)
    (hkt : 9 ≤ kt) (Fam : γ → Finset (Finset (E (n+b) n)))
    (hmem : ∀ ρ X, X ∈ Fam ρ → IsMatching X ∧ kt ≤ X.card)
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ x, x.1 ∈ Ω → CState.Inv n' (s₀ x).slots.length (s₀ x))
    (N₂ L : ℕ) {A : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (enc : ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ j, Set.InjOn (enc j)
      ↑((Ω.sigma fun ρ => (Fam ρ).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)))
    (hlayer : ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (Fam ρ).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)),
      (enc j y).2 ∈ Deferred.words j N₂ L ∧ (s₀ y.1).slots.length = wordA (enc j y).2 ∧
        (enc j y).1 ∈ layer (m+b) m (m-n+wordα (enc j y).2))
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card) :
    ∃ ρ ∈ Ω, weightSum (Fam ρ) ≤ 1/100 := by
  have hF0 : (0:ℝ) < n'/3 := by linarith
  have code : ∀ i ∈ (univ : Finset Unit), ∀ j, DecoderCode m n b Ω
      (fun ρ => Fam ρ) (n'/3) A 1 j := by
    intro _ _ j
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
        hinj := hinj j
        hw := hlayer j
        hweight := words_hweight (by exact_mod_cast hn0) hA0 hAx (by linarith) hN hL le_rfl }
  obtain ⟨ρ, hρ, hw⟩ := decoder_skeleton (m := m) (n := n) (b := b) Ω hΩ (univ : Finset Unit)
    (fun ρ _ => Fam ρ) kt n
    (fun _ _ _ _ X hX => ⟨(hmem _ _ hX).2,
      (matching_card_le (hmem _ _ hX).1).trans (Nat.le_add_left _ _)⟩)
    hF0 zero_le_one hb hn hA0 hA hLy code (hsmall_one hkt)
  refine ⟨ρ, hρ, ?_⟩
  have e : (univ : Finset Unit).biUnion (fun _ => Fam ρ)
      = Fam ρ := by
    ext X; simp
  rw [e] at hw
  exact hw

/-- The union family capped at `2|X| ≤ D`. -/
def unionFamilyLe (n b ks kt D : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  (unionFamily n b ks kt fam query sat).filter fun X => 2 * X.card ≤ D

lemma mem_unionFamilyLe {n b ks kt D : ℕ} {fam : List (Term (n+b) n)}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)} {X : Finset (E (n+b) n)}
    (h : X ∈ unionFamilyLe n b ks kt D fam query sat) :
    IsMatching X ∧ kt ≤ X.card ∧ 2 * X.card ≤ D := by
  obtain ⟨h, hle⟩ := mem_filter.mp h
  exact ⟨(mem_unionFamily h).1, (mem_unionFamily h).2, hle⟩

/-- **The tails on `E′ ∪ T′`** from the capped family's weight. -/
theorem union_tails_le (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {ks kt : ℕ}
    {fam : List (Term (n+b) n)} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum (unionFamilyLe n b ks kt D fam query sat) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ E' : Finset (E (n+b) n), IsMatching E' → E'.card < ks → ∀ U ⊆ E',
            ∀ T' ∈ globalFamily E' U kt fam query sat, 2 * (E' ∪ T').card ≤ D →
              ZeroAt S v (2 * (E' ∪ T').card)
                (MvPolynomial.rename x (Mobius.mon (K := ZMod p) (E' ∪ T'))) := by
  have hF : ∀ X ∈ unionFamilyLe n b ks kt D fam query sat, IsMatching X ∧ 2*X.card ≤ D :=
    fun X hX => ⟨(mem_unionFamilyLe hX).1, (mem_unionFamilyLe hX).2.2⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn _ hF hw
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  refine ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv E' hm hc' U hU T' hT' hle => ?_⟩
  by_cases hM : IsMatching (E' ∪ T')
  · refine hT v hv _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨E', U⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm, hc'⟩, mem_powerset.mpr hU⟩,
      mem_image.mpr ⟨T', hT', rfl⟩⟩, hM⟩, hle⟩)
  · rw [ZeroAt, hx.ev_nonmatching hM]
    exact (S.R _).zero_mem

/-- A witness path for a pair: its log and the starting `used`. -/
structure UnionWitness (m n : ℕ) where
  log : List (Step m n)
  used₀ : Finset (Vtx m n)

/-- `s₀` at the witness of a pair. -/
def s₀U {m n : ℕ} {γ : Type} (fam : γ → List (Term m n))
    (wit : (Σ _ : γ, Finset (E m n)) → UnionWitness m n) (x : Σ _ : γ, Finset (E m n)) :
    CState (Vtx m n) :=
  s₀ (fam x.1) (wit x).log (wit x).used₀

/-- **`CState.Inv` at the witness**, for a support of size `≤ D/2` with `12·D ≤ n′`. -/
theorem s₀U_inv {m n : ℕ} {γ : Type} (fam : γ → List (Term m n))
    (wit : (Σ _ : γ, Finset (E m n)) → UnionWitness m n) (x : Σ _ : γ, Finset (E m n))
    {n' : ℝ} {D : ℕ}
    (hsl : ∀ d ∈ slotsAux (fam x.1) (wit x).log.reverse ∅ ∅, n' ≤ (d.1.card : ℝ) ∧
      ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hcent : (centersAux (wit x).log.reverse).length ≤ x.2.card)
    (hused : (wit x).used₀.card ≤ 3 * x.2.card)
    (hsize : 2 * x.2.card ≤ D) (hD : 12 * (D:ℝ) ≤ n') :
    CState.Inv n' (s₀U fam wit x).slots.length (s₀U fam wit x) := by
  have h := s₀_inv (fam x.1) (wit x).log (wit x).used₀ hsl ?_
  · have e : (s₀U fam wit x).slots.length = (centersAux (wit x).log.reverse).length :=
      slots_length _ _ _ _
    rw [e]; exact h
  · have h1 : ((wit x).used₀.card + (centersAux (wit x).log.reverse).length : ℝ) ≤
        4 * x.2.card := by exact_mod_cast (by omega : (wit x).used₀.card +
          (centersAux (wit x).log.reverse).length ≤ 4 * x.2.card)
    have h2 : (2 * x.2.card : ℝ) ≤ D := by exact_mod_cast hsize
    linarith

end TheoremP.Mobius.Stage
