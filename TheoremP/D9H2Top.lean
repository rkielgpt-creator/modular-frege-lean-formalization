module

public import TheoremP.D9FreshWit
public import TheoremP.D9SupportList
public import TheoremP.D9OddGate

@[expose] public section

/-!
# H2 at the top: the decoder, the tail window and `H2mid` for every `OddFam` family

One theorem, `h2_top`, takes item 2 of the 6d−9 port from the decoder frame to the odd side's
input `hF` (`odd_gate_params`): for ≤ `|I|` families `F i ρ` (one per `OddFam` family), with
the encoder `enc` of `D9Enc` on the tree side `TreeSide.ofLog` read off `supWit`:

* `assembly_list` (one restriction `ρ` with weightSum ≤ 1/100 over all families);
* `supWit_inv_all` (H-fict through `CState.Inv`), `hlayer_supWit` (`hlayer` (ii), (iii), with
  `counting_spec` and freshness inside), `words_hweight`;
* `support_killF_list` (one tail window) and `h2mid_of_killF` (`H2mid` per family).

**Remaining inputs, named as hypotheses** (everything else is proved):

* `hsat` — **saturation bounds (third seat)**: the slot degree bounds at every witness (`hsl`
  of `supWit_inv_all`);
* `hwords` — **saturation bounds (third seat)**: `hlayer` (i), the word lies in
  `Deferred.words j N₂ L` (`256e ≤ j + 1`);
* `hinj` — **H-inj (second seat's edge steps, with the dyadic seat's `hsound` through
  `D9Identify`)**: `enc` is injective on each layer;
* `hlink` — **the literal link (companion reader)**: every `OddFam` family of the odd list
  `Js ρ` is one of the `F i ρ`;
* `hrest` — tags off the star answers are never `0` (the word convention, second seat).

Plus the numeric side conditions of the decoder and of `controlled_tail` (`hI`, `hn'`, `hD12`,
`hb`, `hn`, `hA`, `hLy`, `hη`, `hDη`, `hB`, `hlog`, `hS`, `hbp`, `hnη`, `hkH`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- The order of `TreeSide.ofLog` lists `T` exactly once. -/
lemma orderOf_length {a c : ℕ} (log : List (Step a c)) (T : Finset (E a c))
    (hst : TreeStars log T) : (orderOf log T).length = T.card := by
  have hnd : (orderOf log T).Nodup := by
    refine List.nodup_append.mpr ⟨hst.1, nodup_toList _, ?_⟩
    intro e he f hf
    rw [mem_toList, mem_filter] at hf
    rintro rfl; exact hf.2 he
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  simp only [List.mem_toFinset, Deferred.orderOf, List.mem_append, mem_toList, mem_filter]
  constructor
  · rintro (h | h)
    · exact hst.2 e h
    · exact h.1
  · intro h
    by_cases hs : e ∈ logStars log.reverse
    · exact Or.inl hs
    · exact Or.inr ⟨h, hs⟩

variable {m n b : ℕ}

set_option maxHeartbeats 4000000 in
/-- **H2 at the top, for any predicate `Good ρ` naming the families** (`h2_top` takes
`Good ρ = OddFam (Js ρ)`, `h2_top_regime` takes `OddFamL`). -/
theorem h2_top_fam {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (k H ks D : ℕ) (hk : 9 ≤ k) (hI : 128000 * I.card ≤ 4^k)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (n' : ℝ) (hn' : 3 ≤ n') (hD12 : 12 * (D:ℝ) ≤ n')
    (N₂ L : ℕ) {Aw : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ Aw) (hAx : 3 * Aw / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (hb : b ≤ n) (hnm : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*Aw)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    -- the word data (second seat)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : ι → ∀ j, WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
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
      mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ Deferred.words j N₂ L)
    -- H-inj (second seat's edge steps, dyadic seat's `hsound`)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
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
  obtain ⟨ρ, hρ, hw⟩ := assembly_list (m := m) Ω hΩ I k hI Fam hmem n' hn'
    (fun i x => s₀U (F i) (supWit ks k D (F i) query sat) x)
    (fun i x _ => supWit_inv_all ks k D (F i) query sat (by linarith)
      (hsat i) hD12 x)
    N₂ L hn0 hA0 hAx hN hL
    (fun i j y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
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
        (Wp i j) y hyF (hrest i y.1.1 y.1.2) hy2 hj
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

/-- **H2 at the top.** -/
theorem h2_top {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (k H ks D : ℕ) (hk : 9 ≤ k) (hI : 128000 * I.card ≤ 4^k)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (n' : ℝ) (hn' : 3 ≤ n') (hD12 : 12 * (D:ℝ) ≤ n')
    (N₂ L : ℕ) {Aw : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ Aw) (hAx : 3 * Aw / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (hb : b ≤ n) (hnm : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*Aw)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    -- the word data (second seat)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : ι → ∀ j, WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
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
      mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ Deferred.words j N₂ L)
    -- H-inj (second seat's edge steps, dyadic seat's `hsound`)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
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
    (Js : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ ρ ∈ Ω, ∀ fam, Leaves.OddFam (Js ρ) fam → ∃ i ∈ I, F i ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ fam, Leaves.OddFam (Js ρ) fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam H :=
  h2_top_fam I Ω hΩ k H ks D hk hI F query sat n' hn' hD12 N₂ L hn0 hA0 hAx hN hL hb hnm hA hLy bit tagRest hrest Wp hsat hwords hinj p a η Sz hη hDη hB hlog hS hbp hnη hks hkH (fun ρ => Leaves.OddFam (Js ρ)) hlink

end TheoremP.Mobius.Stage
