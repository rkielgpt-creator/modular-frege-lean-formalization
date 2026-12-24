module

public import TheoremP.D9H2Top
public import TheoremP.D9WordsX

@[expose] public section

/-!
# H2 at the top with the extended words (`mkWordX`, `wordsX`; after PR 894)

`h2_top` with the `D9Words` alphabet cannot have an injective `enc` (lead's warning, 23:09
UTC).  Here the encoder writes `mkWordX` (star partner on tag-0, center/commit index on tag-0/1
positions, MS l. 106, 120) and the decoder counts `wordsX`:

* `assembly_listX`: `assembly_list` with `W = WordX j N₂ L Qw`, H-words by `wordsX_hweight`
  under `N₂ ≤ 2n′` and `18·A·Qw/n ≤ 3/4096`;
* `h2_top_famX`: `h2_top_fam` with `enc (EncData.ofRestriction centers (mkWordX S Wp)) S`;
  `hlayer` (ii)–(iii) still from `hlayer_supWit` (the counting is that of `toWord`, and `ρ′`
  does not depend on the word).

Remaining inputs as in `h2_top_fam`: `hsat`, `hwords` (now `mkWordX … ∈ wordsX`, i.e. its
`toWord ∈ words`), `hinj` (for `mkWordX`), `hlink`, `hrest`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

theorem assembly_listX {m n b : ℕ} {γ ι : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty)
    (I : Finset ι) (kt : ℕ) (hI : 128000 * I.card ≤ 4^kt)
    (Fam : γ → ι → Finset (Finset (E (n+b) n)))
    (hmem : ∀ ρ i X, X ∈ Fam ρ i → IsMatching X ∧ kt ≤ X.card)
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : ι → (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ i x, x.1 ∈ Ω → CState.Inv n' (s₀ i x).slots.length (s₀ i x))
    (N₂ L Qw : ℕ) {A : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A)
    (hNF : (N₂:ℝ) ≤ 6 * (n'/3)) (hAQ : 3 * (6 * A * Qw) / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (enc : ι → ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × WordX j N₂ L Qw)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn (enc i j)
      ↑((Ω.sigma fun ρ => (Fam ρ i).filter fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ i x).slots.length (s₀ i x)))
    (hlayer : ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (Fam ρ i).filter fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ i x).slots.length (s₀ i x)),
      (enc i j y).2 ∈ wordsX j N₂ L Qw ∧ (s₀ i y.1).slots.length = wordA (enc i j y).2.toWord ∧
        (enc i j y).1 ∈ layer (m+b) m (m-n+wordα (enc i j y).2.toWord))
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card) :
    ∃ ρ ∈ Ω, weightSum (I.biUnion (Fam ρ)) ≤ 1/100 := by
  have hF0 : (0:ℝ) < n'/3 := by linarith
  have code : ∀ i ∈ I, ∀ j, DecoderCode m n b Ω (fun ρ => Fam ρ i) (n'/3) A 1 j := by
    intro i hi j
    exact
      { δ := List β
        fict := fun x => transcripts CState.opts CState.next (s₀ i x).slots.length (s₀ i x)
        a := fun x => (s₀ i x).slots.length
        hfict := fun x hx => cstate_fict (by linarith) _ (s₀ i x)
          (hInv i x (mem_sigma.mp hx).1)
        W := WordX j N₂ L Qw
        words := wordsX j N₂ L Qw
        wa := fun w => wordA w.toWord
        α := fun w => wordα w.toWord
        enc := enc i j
        hinj := hinj i hi j
        hw := hlayer i hi j
        hweight := wordsX_hweight (by exact_mod_cast hn0) hA0 hF0 hNF hAQ hN hL le_rfl }
  exact decoder_skeleton (m := m) (n := n) (b := b) Ω hΩ I Fam kt n
    (fun ρ _ i _ X hX => ⟨(hmem ρ i X hX).2,
      (matching_card_le (hmem ρ i X hX).1).trans (Nat.le_add_left _ _)⟩)
    hF0 zero_le_one hb hn hA0 hA hLy code (hsmall_list I hI)


variable {m n b : ℕ}

/-- **`used₀` covers the final support** (referee, PR 897; MS l. 89): for every counted `T`,
the witness's `used₀` is `ends T` for this `T` itself (the whole support `P ∪ B′` of a cut
state of the tree, not a prefix of the path), so every endpoint of every edge of `T` (later
commitments included) is in `used₀`, and no fictitious partner can be one of them. -/
theorem supWit_used_final {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    (supWit ks kt D fam query sat x).used₀ = ends x.2 ∧
      (∃ p : (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) × State (n+b) n,
        p.2 ∈ treeSt p.1.1 p.1.2 kt (fam x.1) (query x.1) (sat x.1) (kt+1) ⟨∅, ∅, 0, [], []⟩ ∧
        x.2 ∈ allSupports kt p.2.P p.2.B ∧ (supWit ks kt D fam query sat x).log = p.2.log) ∧
      ∀ e ∈ x.2, Sum.inl e.1 ∈ (supWit ks kt D fam query sat x).used₀ ∧
        Sum.inr e.2 ∈ (supWit ks kt D fam query sat x).used₀ := by
  have hc := Classical.choose_spec (exists_cut_of_mem hx)
  have hw : supWit ks kt D fam query sat x =
      ⟨(Classical.choose (exists_cut_of_mem hx)).2.log, ends x.2⟩ := by
    rw [supWit, dif_pos hx]
  rw [hw]
  exact ⟨rfl, ⟨_, hc.2.1, hc.2.2, rfl⟩, fun e he => ends_mem he⟩

set_option maxHeartbeats 4000000 in
theorem h2_top_famX {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (k H ks D : ℕ) (hk : 9 ≤ k) (hI : 128000 * I.card ≤ 4^k)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (n' : ℝ) (hn' : 3 ≤ n') (hD12 : 12 * (D:ℝ) ≤ n')
    (N₂ L Qw : ℕ) {Aw : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ Aw)
    (hNF : (N₂:ℝ) ≤ 6 * (n'/3)) (hAQ : 3 * (6 * Aw * Qw) / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (hb : b ≤ n) (hnm : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*Aw)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    -- the word data (second seat)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : ι → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L Qw)
    -- saturation bounds (third seat): slot degrees at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b ks k D (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit ks k D (F i) query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    -- saturation bounds (third seat): `hlayer` (i)
    (hwords : ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j N₂ L Qw)
    -- H-inj (second seat's edge steps, dyadic seat's `hsound`)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)))
    -- the tail step (`controlled_tail`)
    (p a η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hDη : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    (hbp : b = p^a) (hnη : n = 2*(16384*b*η^2)^2) (hks : ks = 2 * k) (hkH : 2 * (k + H) ≤ D)
    -- the literal link (companion reader)
    (Good : Restriction (m+b) m (n+b) n → List (Term (n+b) n) → Prop)
    (hlink : ∀ ρ ∈ Ω, ∀ fam, Good ρ fam → ∃ i ∈ I, F i ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ fam, Good ρ fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam H := by
  -- the decoder
  set Fam : Restriction (m+b) m (n+b) n → ι → Finset (Finset (E (n+b) n)) :=
    fun ρ i => supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) with hFam
  have hmem : ∀ ρ i X, X ∈ Fam ρ i → IsMatching X ∧ k ≤ X.card := fun ρ i X hX =>
    ⟨(mem_supportFamily hX).1, (mem_supportFamily hX).2.1⟩
  obtain ⟨ρ, hρ, hw⟩ := assembly_listX (m := m) Ω hΩ I k hI Fam hmem n' hn'
    (fun i x => s₀U (F i) (supWit ks k D (F i) query sat) x)
    (fun i x _ => supWit_inv_all ks k D (F i) query sat (by linarith)
      (hsat i) hD12 x)
    N₂ L Qw hn0 hA0 hNF hAQ hN hL
    (fun i j y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
    hinj
    (fun i hi j y hy => by
      obtain ⟨hy1, hy2⟩ := mem_sigma.mp hy
      obtain ⟨-, hyT⟩ := mem_sigma.mp hy1
      obtain ⟨hyF, hcard⟩ := mem_filter.mp hyT
      have hst := supWit_treeStars ks k D (F i) query sat y.1 hyF
      have hj : ((TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagRest i)).order y.1.1 y.1.2).length = j := by
        rw [← hcard]
        exact orderOf_length _ _ hst
      obtain ⟨h2, h3⟩ := hlayer_supWit (F i) query sat (bit i) (tagRest i)
        (Wp i j).toWordParams y hyF (hrest i y.1.1 y.1.2) hy2 hj
      exact ⟨hwords i hi j y hy, h2, h3⟩)
    hb hnm hA hLy
  -- one tail window for all families
  obtain ⟨K, h, κ, hkd, hκ, rest⟩ := support_killF_list p a D η Sz hη hDη hB hlog hS hbp hnη
    (ks := ks) (k := k) (H := H) hkH I (fam := fun i => F i ρ) (query := query ρ)
    (sat := sat ρ) hw
  refine ⟨ρ, hρ, K, h, κ, hkd, hκ, ?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc, W, Y, T, win, h1, h2, h3, hT⟩ := rest S x hx ha hr
  refine ⟨hc, W, Y, T, win, h1, h2, h3, fun v hv fam hfam => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hlink ρ hρ fam hfam
  exact Leaves.h2mid_of_killF fun Es hEs hcard U hU =>
    hT v hv i hi Es hEs (hks ▸ hcard) U hU

end TheoremP.Mobius.Stage
