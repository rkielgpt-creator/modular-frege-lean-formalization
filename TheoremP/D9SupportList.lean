module

public import TheoremP.D9SupportKill

@[expose] public section

/-!
# One tail window for a list of families (port item 2, `OddFam`)

The odd side uses the gate laws on at most `4m + 2` subfamilies of its list (`OddFam`,
`D9OddGate`).  As in the text (MixedSwitching l. 120: the only union bound is over the
families and output choices), the decoder takes a union bound over the families `I`:

* `hsmall_list`: `|I|·640·4^{−k} ≤ 1/200` once `128000·|I| ≤ 4^k`;
  `hsmall_concrete`: this holds when `|I| ≤ 2^{r+3}` and `k ≥ r + 20` (at the port's
  `k = 2^20·6(r+1)` with `|I| ≤ 4m + 2`, `m ≤ 2^r`, with a huge margin).
* `hsmall_regime`: at the text's regime (MixedSwitching.md l. 7: `S = 2^r`,
  `k = 2^20·6(r+1)`) and fan-in `m ≤ S`, `128000·(5m+2) ≤ 4^k`; `hsmall_log` is the
  general form `log₂ N ≤ 2k − 17`.
* `assembly_list`: one restriction `ρ` with `weightSum (⋃_{i∈I} Fam ρ i) ≤ 1/100`.
* `support_killF_list`: through `controlled_tail`, **one** tail window on which
  `KillF S x v Es (globalFamily Es U k (fam i) …) (k + H) |Es|` holds for every family
  `i ∈ I`, every seed `Es` of size `< ks` and every `U ⊆ Es`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- `hsmall` for `|I|` families, `Q = 1`. -/
lemma hsmall_list {ι : Type} (I : Finset ι) {kt : ℕ} (h : 128000 * I.card ≤ 4^kt) :
    (I.card : ℝ) * (1 * (640 * (1/4 : ℝ)^kt)) ≤ 1/200 := by
  have h' : (128000 : ℝ) * I.card ≤ 4^kt := by exact_mod_cast h
  have h4 : (0:ℝ) < 4^kt := by positivity
  rw [one_div_pow, one_mul]
  rw [show (I.card : ℝ) * (640 * (1 / 4^kt)) = 640 * I.card / 4^kt by ring, div_le_iff₀ h4]
  linarith

/-- The concrete check: `|I| ≤ 2^{r+3}` and `k ≥ r + 20` give `128000·|I| ≤ 4^k`. -/
lemma hsmall_concrete {N r kt : ℕ} (hN : N ≤ 2^(r+3)) (hk : r + 20 ≤ kt) :
    128000 * N ≤ 4^kt := by
  calc 128000 * N ≤ 2^17 * 2^(r+3) := Nat.mul_le_mul (by norm_num) hN
    _ = 2^(r+20) := by rw [← pow_add]; ring_nf
    _ ≤ 2^kt := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 4^kt := Nat.pow_le_pow_left (by norm_num) _

/-- The general form of the check: `log₂ N ≤ 2k − 17` gives `128000·N ≤ 4^k`. -/
lemma hsmall_log {N kt : ℕ} (hN : N ≤ 2^(2*kt - 17)) (hk : 17 ≤ 2*kt) :
    128000 * N ≤ 4^kt := by
  calc 128000 * N ≤ 2^17 * 2^(2*kt - 17) := Nat.mul_le_mul (by norm_num) hN
    _ = 2^(2*kt) := by rw [← pow_add]; congr 1; omega
    _ = 4^kt := by rw [pow_mul]; norm_num

/-- **The text's regime** (MixedSwitching.md at fc40ea4, l. 7: `S = 2^r`, `t = 6(r+1)`,
`k = 2^20 t`): the odd side's fan-in `m ≤ S` gives `128000·(5m + 2) ≤ 4^k`, so the union
over the `≤ 5m + 2` `OddFam` families (with a `[diffTerm J]` family at seed `∅` per child) is paid (`hsmall_list`). -/
lemma hsmall_regime {m r : ℕ} (hm : m ≤ 2^r) :
    128000 * (5*m + 2) ≤ 4^(2^20 * (6*(r+1))) := by
  refine hsmall_concrete (r := r) ?_ ?_
  · have : 2^(r+3) = 8 * 2^r := by rw [pow_add]; ring
    have h1 : 1 ≤ 2^r := Nat.one_le_two_pow
    omega
  · have : r + 1 ≤ 2^20 * (r+1) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega

/-- **Item 2 for a list of families**: one restriction for all of them. -/
theorem assembly_list {m n b : ℕ} {γ ι : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty)
    (I : Finset ι) (kt : ℕ) (hI : 128000 * I.card ≤ 4^kt)
    (Fam : γ → ι → Finset (Finset (E (n+b) n)))
    (hmem : ∀ ρ i X, X ∈ Fam ρ i → IsMatching X ∧ kt ≤ X.card)
    {β : Type} [DecidableEq β] (n' : ℝ) (hn' : 3 ≤ n')
    (s₀ : ι → (Σ _ : γ, Finset (E (n+b) n)) → CState β)
    (hInv : ∀ i x, x.1 ∈ Ω → CState.Inv n' (s₀ i x).slots.length (s₀ i x))
    (N₂ L : ℕ) {A : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (enc : ι → ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List β) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn (enc i j)
      ↑((Ω.sigma fun ρ => (Fam ρ i).filter fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next (s₀ i x).slots.length (s₀ i x)))
    (hlayer : ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (Fam ρ i).filter fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next (s₀ i x).slots.length (s₀ i x)),
      (enc i j y).2 ∈ Deferred.words j N₂ L ∧ (s₀ i y.1).slots.length = wordA (enc i j y).2 ∧
        (enc i j y).1 ∈ layer (m+b) m (m-n+wordα (enc i j y).2))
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
        W := Word j N₂ L
        words := Deferred.words j N₂ L
        wa := wordA
        α := wordα
        enc := enc i j
        hinj := hinj i hi j
        hw := hlayer i hi j
        hweight := words_hweight (by exact_mod_cast hn0) hA0 hAx (by linarith) hN hL le_rfl }
  exact decoder_skeleton (m := m) (n := n) (b := b) Ω hΩ I Fam kt n
    (fun ρ _ i _ X hX => ⟨(hmem ρ i X hX).2,
      (matching_card_le (hmem ρ i X hX).1).trans (Nat.le_add_left _ _)⟩)
    hF0 zero_le_one hb hn hA0 hA hLy code (hsmall_list I hI)

/-- **One tail window for all families.** -/
theorem support_killF_list (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {ks k H : ℕ}
    (hkH : 2 * (k + H) ≤ D) {ι : Type} (I : Finset ι)
    {fam : ι → List (Term (n+b) n)} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum (I.biUnion fun i => supportFamily n b ks k D (fam i) query sat) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ i ∈ I, ∀ Es : Finset (E (n+b) n), IsMatching Es → Es.card < ks →
            ∀ U ⊆ Es,
            Leaves.KillF S x v Es (globalFamily Es U k (fam i) query sat) (k + H) Es.card := by
  have hF : ∀ X ∈ I.biUnion (fun i => supportFamily n b ks k D (fam i) query sat),
      IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨i, _, hX⟩ := mem_biUnion.mp hX
    exact ⟨(mem_supportFamily hX).1, (mem_supportFamily hX).2.2⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn _ hF hw
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  refine ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv i hi Es hm hc' U hU => ?_⟩
  refine Leaves.killF_of_old fun T' hT' hle => hT v hv T' ?_
  exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨Es, U⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm, hc'⟩, mem_powerset.mpr hU⟩, hT'⟩,
    by omega⟩⟩

end TheoremP.Mobius.Stage
