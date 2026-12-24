module

public import TheoremP.D9Mid

@[expose] public section

/-!
# The single union family `{E′ ∪ T′}` (port item 2, lead's ruling of 22 Dec)

The union bound over seeds is unaffordable (`|smallIdx| ≥ (n/2k)^{2k−1} ≫ 4^k`).  As in the
hand proof (node value `X_E·[X_P ∏(1 − X_b)]_{<k}`), the seed is part of every support: the
tails needed are `X_{E′ ∪ T′} ≡ 0` at level `2|E′ ∪ T′|`, and the decoder counts the single
family `unionFamily` of the matchings `E′ ∪ T′` (`T′ ∈ globalFamily E′ U …`, `U ⊆ E′`,
`E′` a small seed).  The word marks each edge as seed or tree (the seed bit of `D9Words`),
so the decoder recovers `E′` from the support and rebuilds the tree path from `(ρ, E′)`;
that reconstruction is part of `hinj`.

* `assembly_union`: one restriction with `weightSum (unionFamily) ≤ 1/100`, with `Q = 1`
  and `hsmall` discharged for `k ≥ 9` (`hsmall_one`: `640·4^{−k} ≤ 1/200`).
* `union_tails`: through `controlled_tail`, `X_{E′ ∪ T′} ≡ 0` at level `2|E′ ∪ T′|` for
  every seed, subset and member with `2|E′ ∪ T′| ≤ D`, on the tail subspace (non-matchings
  vanish outright, `EdgeMap.ev_nonmatching`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- The single family: the matchings `E′ ∪ T′`. -/
def unionFamily (n b ks kt : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  ((smallIdx n b ks).biUnion fun i =>
    (globalFamily i.1 i.2 kt fam query sat).image (i.1 ∪ ·)).filter IsMatching

lemma mem_unionFamily {n b ks kt : ℕ} {fam : List (Term (n+b) n)}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)} {X : Finset (E (n+b) n)}
    (h : X ∈ unionFamily n b ks kt fam query sat) : IsMatching X ∧ kt ≤ X.card := by
  obtain ⟨h, hm⟩ := mem_filter.mp h
  obtain ⟨i, _, h⟩ := mem_biUnion.mp h
  obtain ⟨T', hT', rfl⟩ := mem_image.mp h
  exact ⟨hm, (mem_globalFamily hT').2.trans (card_le_card subset_union_right)⟩

/-- `hsmall` for one family, `Q = 1`. -/
lemma hsmall_one {kt : ℕ} (hk : 9 ≤ kt) :
    ((univ : Finset Unit).card : ℝ) * (1 * (640 * (1/4 : ℝ)^kt)) ≤ 1/200 := by
  have : (1/4 : ℝ)^kt ≤ (1/4)^9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  simp only [card_univ, Fintype.card_unit, Nat.cast_one, one_mul]
  nlinarith

/-- **Item 2 on the single union family.** -/
theorem assembly_union {m n b : ℕ} {γ : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (ks kt : ℕ)
    (hkt : 9 ≤ kt) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n))
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ x, x.1 ∈ Ω → CState.Inv n' (s₀ x).slots.length (s₀ x))
    (N₂ L : ℕ) {A : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (enc : ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ j, Set.InjOn (enc j)
      ↑((Ω.sigma fun ρ => (unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)))
    (hlayer : ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ x).slots.length (s₀ x)),
      (enc j y).2 ∈ Deferred.words j N₂ L ∧ (s₀ y.1).slots.length = wordA (enc j y).2 ∧
        (enc j y).1 ∈ layer (m+b) m (m-n+wordα (enc j y).2))
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card) :
    ∃ ρ ∈ Ω, weightSum (unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ)) ≤ 1/100 := by
  have hF0 : (0:ℝ) < n'/3 := by linarith
  have code : ∀ i ∈ (univ : Finset Unit), ∀ j, DecoderCode m n b Ω
      (fun ρ => unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ)) (n'/3) A 1 j := by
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
    (fun ρ _ => unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ)) kt n
    (fun _ _ _ _ X hX => ⟨(mem_unionFamily hX).2,
      (matching_card_le (mem_unionFamily hX).1).trans (Nat.le_add_left _ _)⟩)
    hF0 zero_le_one hb hn hA0 hA hLy code (hsmall_one hkt)
  refine ⟨ρ, hρ, ?_⟩
  have e : (univ : Finset Unit).biUnion (fun _ => unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ))
      = unionFamily n b ks kt (fam ρ) (query ρ) (sat ρ) := by
    ext X; simp
  rw [e] at hw
  exact hw

/-- **The tails on `E′ ∪ T′`** in the consumers' form, on the tail subspace. -/
theorem union_tails (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {ks kt : ℕ}
    {fam : List (Term (n+b) n)} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum (unionFamily n b ks kt fam query sat) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ E' : Finset (E (n+b) n), IsMatching E' → E'.card < ks → ∀ U ⊆ E',
            ∀ T' ∈ globalFamily E' U kt fam query sat, 2 * (E' ∪ T').card ≤ D →
              ZeroAt S v (2 * (E' ∪ T').card)
                (MvPolynomial.rename x (Mobius.mon (K := ZMod p) (E' ∪ T'))) := by
  set F := (unionFamily n b ks kt fam query sat).filter fun X => 2 * X.card ≤ D
  have hF : ∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨hX, hle⟩ := mem_filter.mp hX
    exact ⟨(mem_unionFamily hX).1, hle⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn F hF
    ((weightSum_filter_le _ (fun X => 2 * X.card ≤ D)).trans hw)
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

end TheoremP.Mobius.Stage
