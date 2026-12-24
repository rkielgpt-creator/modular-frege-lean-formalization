module

public import TheoremP.D9UnionState
public import TheoremP.D9CutCenters

@[expose] public section

/-!
# The support family of distinct `T` (port item 2, lead's ruling of 22 Dec, 22:26)

Following the text: the decoder counts the **distinct** supports `T = P ∪ Q` over all seeds and
recovers only `(ρ, T)`, never `E`; only discovered seed edges are in `T` (and carry the seed
tag); `X_E` stays outside, and H2 is `X_T ≡ 0` at `2|T|`.  So the family is one set,
`supportFamily` (capped at `2|T| ≤ D`), counted once (`assembly_family` applies as is: its
members are matchings of size `≥ kt`, `mem_supportFamily`).

Wiring `s₀U_inv`: each member `T` has a cut state of some seed's tree with
`T ∈ allSupports` (`exists_state_of_mem_globalFamily`); its log is the witness (`supWit`),
and `used₀` is the set of endpoints of `T` (discovered edges only, `≤ 2|T|`).  Then
`#centers ≤ |P| ≤ |T|` (`cut_centers_le`), and `supWit_inv` gives `CState.Inv` from the
saturation bounds at the emitted slots and `12·D ≤ n′` (with `D ≥ 6k + 2H` for the cap the
tails need).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Deferred

variable {n b : ℕ}

/-- The distinct supports over all seeds, capped at `2|T| ≤ D`. -/
def supportFamily (n b ks kt D : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  ((smallIdx n b ks).biUnion fun i => globalFamily i.1 i.2 kt fam query sat).filter
    fun T => 2 * T.card ≤ D

lemma mem_supportFamily {ks kt D : ℕ} {fam : List (Term (n+b) n)}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)} {T : Finset (E (n+b) n)}
    (h : T ∈ supportFamily n b ks kt D fam query sat) :
    IsMatching T ∧ kt ≤ T.card ∧ 2 * T.card ≤ D := by
  obtain ⟨h, hle⟩ := mem_filter.mp h
  obtain ⟨i, _, h⟩ := mem_biUnion.mp h
  exact ⟨(mem_globalFamily h).1, (mem_globalFamily h).2, hle⟩

/-- A member has a seed and a cut state producing it. -/
lemma exists_cut_of_mem {ks kt D : ℕ} {fam : List (Term (n+b) n)}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)} {T : Finset (E (n+b) n)}
    (h : T ∈ supportFamily n b ks kt D fam query sat) :
    ∃ p : (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) × State (n+b) n,
      p.1 ∈ smallIdx n b ks ∧
      p.2 ∈ treeSt p.1.1 p.1.2 kt fam query sat (kt+1) ⟨∅, ∅, 0, [], []⟩ ∧
      T ∈ allSupports kt p.2.P p.2.B := by
  obtain ⟨h, -⟩ := mem_filter.mp h
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
  obtain ⟨st, hst, hT⟩ := exists_state_of_mem_globalFamily i.1 i.2 kt fam query sat h
  exact ⟨(i, st), hi, hst, hT⟩

/-- The endpoints of a set of edges. -/
def ends {a c : ℕ} (T : Finset (E a c)) : Finset (Vtx a c) :=
  T.image (fun e => Sum.inl e.1) ∪ T.image (fun e => Sum.inr e.2)

lemma ends_card {a c : ℕ} (T : Finset (E a c)) : (ends T).card ≤ 2 * T.card := by
  have h1 := card_image_le (s := T) (f := fun e => (Sum.inl e.1 : Vtx a c))
  have h2 := card_image_le (s := T) (f := fun e => (Sum.inr e.2 : Vtx a c))
  exact (card_union_le _ _).trans (by omega)

/-- **The witness of a pair**: the log of a producing cut state, and the endpoints of `T`. -/
def supWit {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n)) :
    UnionWitness (n+b) n :=
  if h : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1) then
    ⟨(Classical.choose (exists_cut_of_mem h)).2.log, ends x.2⟩
  else ⟨[], ∅⟩

/-- **`CState.Inv` at the witness of every member.** -/
theorem supWit_inv {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    (hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) {n' : ℝ}
    (hsl : ∀ d ∈ slotsAux (fam x.1) (supWit ks kt D fam query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hD : 12 * (D:ℝ) ≤ n') :
    CState.Inv n' (s₀U fam (supWit ks kt D fam query sat) x).slots.length
      (s₀U fam (supWit ks kt D fam query sat) x) := by
  have hc := Classical.choose_spec (exists_cut_of_mem hx)
  have hw : supWit ks kt D fam query sat x =
      ⟨(Classical.choose (exists_cut_of_mem hx)).2.log, ends x.2⟩ := by
    rw [supWit, dif_pos hx]
  refine s₀U_inv fam _ x hsl ?_ ?_ (mem_supportFamily hx).2.2 hD
  · rw [hw]
    exact (cut_centers_le _ _ _ _ _ _ hc.2.1).trans
      (card_le_card (mem_allSupports_iff hc.2.2).2.2)
  · rw [hw]
    exact (ends_card _).trans (by omega)

/-- `CState.Inv` for every pair (trivially for non-members: no slots, nothing used). -/
theorem supWit_inv_all {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) {n' : ℝ} (hn' : 0 ≤ n')
    (hsl : ∀ x : Σ _ : γ, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (fam x.1) (supWit ks kt D fam query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hD : 12 * (D:ℝ) ≤ n') (x : Σ _ : γ, Finset (E (n+b) n)) :
    CState.Inv n' (s₀U fam (supWit ks kt D fam query sat) x).slots.length
      (s₀U fam (supWit ks kt D fam query sat) x) := by
  by_cases hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)
  · exact supWit_inv ks kt D fam query sat x hx (hsl x hx) hD
  · have hw : supWit ks kt D fam query sat x = ⟨[], ∅⟩ := by
      rw [supWit, dif_neg hx]
    refine ⟨rfl, ?_, ?_⟩
    · intro d hd
      simp [s₀U, s₀, hw, slotsAux] at hd
    · simp [s₀U, s₀, hw, slotsAux]
      linarith

/-- **Item 2 on the support family**: `assembly_family` with the wired witness. -/
theorem assembly_support {m : ℕ} {γ : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (ks kt D : ℕ)
    (hkt : 9 ≤ kt) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (n' : ℝ) (hn' : 3 ≤ n')
    (hsl : ∀ x : Σ _ : γ, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (fam x.1) (supWit ks kt D fam query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hD : 12 * (D:ℝ) ≤ n')
    (N₂ L : ℕ) {A : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ A) (hAx : 3 * A / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (enc : ∀ j : ℕ, (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), List (Vtx (n+b) n)) →
      Finset (E (m+b) m) × Word j N₂ L)
    (hinj : ∀ j, Set.InjOn (enc j)
      ↑((Ω.sigma fun ρ => (supportFamily n b ks kt D (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U fam (supWit ks kt D fam query sat) x).slots.length
          (s₀U fam (supWit ks kt D fam query sat) x)))
    (hlayer : ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks kt D (fam ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U fam (supWit ks kt D fam query sat) x).slots.length
          (s₀U fam (supWit ks kt D fam query sat) x)),
      (enc j y).2 ∈ Deferred.words j N₂ L ∧
        (s₀U fam (supWit ks kt D fam query sat) y.1).slots.length = wordA (enc j y).2 ∧
        (enc j y).1 ∈ Switch.DNF.layer (m+b) m (m-n+wordα (enc j y).2))
    (hb : b ≤ n) (hn : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hLy : ((Switch.DNF.layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card) :
    ∃ ρ ∈ Ω, weightSum (supportFamily n b ks kt D (fam ρ) (query ρ) (sat ρ)) ≤ 1/100 :=
  assembly_family (m := m) Ω hΩ kt hkt (fun ρ => supportFamily n b ks kt D (fam ρ) (query ρ) (sat ρ))
    (fun _ _ hX => ⟨(mem_supportFamily hX).1, (mem_supportFamily hX).2.1⟩) n' hn'
    (s₀U fam (supWit ks kt D fam query sat))
    (fun x _ => supWit_inv_all ks kt D fam query sat (by linarith) hsl hD x)
    N₂ L hn0 hA0 hAx hN hL enc hinj hlayer hb hn hA hLy

end TheoremP.Mobius.Stage
