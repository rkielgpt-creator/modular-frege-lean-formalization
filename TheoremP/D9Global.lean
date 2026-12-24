module

public import TheoremP.D9Decoder
public import TheoremP.D9Tails

@[expose] public section

/-!
# Item 2 stated on the global support family (port item 2)

`decoder_global`: the decoder skeleton (`decoder_skeleton`) instantiated with the companion's
`globalFamily` (every `allSupports k P B` over every cut node of `root`, `D9Stage`), one
stage tree per restriction `ρ` and per family index `i`.  Its conclusion is one restriction
`ρ ∈ Ω` whose global families have total weight `≤ 1/100`, every member being a matching of
size `≥ k` (`mem_globalFamily`).  That is the input format of `controlled_tail`
(`TailFinal.lean`), whose output is `X_T ≡ 0` at level `2|T|` on the family, i.e. the
hypothesis of `tails_of_supports` / `CutOK.tails` at every cut and of `c_half`.

Named hypotheses (still open, as in `D9Decoder`):
* **H-fict, H-inj, H-layer, H-words**: the fields of `DecoderCode` for `globalFamily`;
* **H-size**: the upper size bound `|T| ≤ k + D` on the global family (the degree bound at
  the cuts, H3); the lower bound `k ≤ |T|` is proved here.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Switch.DNF Graded.Tail Deferred
variable {m n b : ℕ}

lemma mem_foldr_union {α β : Type} [DecidableEq β] (f : α → Finset β) (L : List α) (T : β) :
    T ∈ (L.map f).foldr (· ∪ ·) ∅ ↔ ∃ q ∈ L, T ∈ f q := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

lemma mem_allSupports_iff {k : ℕ} {P B T : Finset (E m n)} (h : T ∈ allSupports k P B) :
    IsMatching T ∧ k ≤ T.card ∧ P ⊆ T :=
  by
  rw [allSupports, mem_filter, mem_image] at h
  obtain ⟨⟨B', _, rfl⟩, hm, hk⟩ := h
  exact ⟨hm, hk, subset_union_left⟩

/-- Every member of the global family is a matching of size `≥ k`. -/
lemma mem_globalFamily {Eset U : Finset (E m n)} {k : ℕ} {family : List (Term m n)}
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    {T : Finset (E m n)} (h : T ∈ globalFamily Eset U k family query sat) :
    IsMatching T ∧ k ≤ T.card := by
  rw [globalFamily, mem_foldr_union] at h
  obtain ⟨q, _, hq⟩ := h
  exact ⟨(mem_allSupports_iff hq).1, (mem_allSupports_iff hq).2.1⟩

/-- **Item 2 on `globalFamily`, conditional** on the decoder's code (H-fict, H-inj,
H-layer, H-words) and the size bound H-size. -/
theorem decoder_global {γ ι : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (I : Finset ι)
    (Eset U : γ → ι → Finset (E (n+b) n)) (fam : γ → ι → List (Term (n+b) n))
    (query : γ → ι → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → ι → State (n+b) n → List (Vtx (n+b) n)) (k D : ℕ)
    (hsize : ∀ ρ ∈ Ω, ∀ i ∈ I, ∀ T ∈ globalFamily (Eset ρ i) (U ρ i) k (fam ρ i) (query ρ i)
      (sat ρ i), T.card ≤ k + D)
    {F A Q : ℝ} (hF0 : 0 < F) (hQ : 0 ≤ Q)
    (hb : b ≤ n) (hn : 2*n ≤ m) (ha : 0 ≤ A) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hL : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    (code : ∀ i ∈ I, ∀ j, DecoderCode m n b Ω
      (fun ρ => globalFamily (Eset ρ i) (U ρ i) k (fam ρ i) (query ρ i) (sat ρ i)) F A Q j)
    (hsmall : (I.card : ℝ) * (Q * (640 * (1/4)^k)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum (I.biUnion fun i =>
        globalFamily (Eset ρ i) (U ρ i) k (fam ρ i) (query ρ i) (sat ρ i)) ≤ 1/100 ∧
      ∀ i ∈ I, ∀ T ∈ globalFamily (Eset ρ i) (U ρ i) k (fam ρ i) (query ρ i) (sat ρ i),
        IsMatching T ∧ k ≤ T.card ∧ T.card ≤ k + D := by
  obtain ⟨ρ, hρ, hw⟩ := decoder_skeleton (m := m) (n := n) (b := b) Ω hΩ I
    (fun ρ i => globalFamily (Eset ρ i) (U ρ i) k (fam ρ i) (query ρ i) (sat ρ i)) k D
    (fun ρ hρ i hi T hT => ⟨(mem_globalFamily hT).2, hsize ρ hρ i hi T hT⟩)
    hF0 hQ hb hn ha hA hL code hsmall
  exact ⟨ρ, hρ, hw, fun i hi T hT =>
    ⟨(mem_globalFamily hT).1, (mem_globalFamily hT).2, hsize ρ hρ i hi T hT⟩⟩

end TheoremP.Mobius.Stage
