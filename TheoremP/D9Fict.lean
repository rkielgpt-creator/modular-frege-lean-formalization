module

public import TheoremP.D9Partners

@[expose] public section

/-!
# H-fict: at least `F^a` fictitious choices (decoder hypothesis of `DecoderCode`)

`MixedSwitching.md`, deferred endpoints: each of the `a` fictitious edges is chosen in turn,
and each choice has at least `n/3` options given the choices made so far.

* `transcripts opts next a s`: the lists of `a` sequential choices from the state `s`, the
  options `opts` and the next state `next` depending on the state.
* `transcripts_card`: if every reachable state has at least `F` options, there are at least
  `F^a` transcripts (they are distinct lists, so this is the number of fictitious choices).
* `transcripts_length`: every transcript has length `a`.
* `fict_card`: the instance with the partner options `Fr \\ (D₁ ∪ D₂ ∪ D₃)` of
  `partner_choices` (`D9Partners`), `F = n/3`: the field `hfict` of `DecoderCode` once
  `fict x` is this set of transcripts and the invariant holds at the start.

Not here: the definition of the states of the actual decoder (which labels are free, the
prior union, the current `C`, the used endpoints) and the proof of the invariant for them.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Deferred
open Finset Classical

variable {σ β : Type} [DecidableEq β]

/-- The transcripts of `a` sequential choices. -/
def transcripts (opts : σ → Finset β) (next : σ → β → σ) : ℕ → σ → Finset (List β)
  | 0, _ => {[]}
  | a+1, s => (opts s).biUnion fun b => (transcripts opts next a (next s b)).image (List.cons b)

lemma transcripts_length (opts : σ → Finset β) (next : σ → β → σ) :
    ∀ (a : ℕ) (s : σ), ∀ l ∈ transcripts opts next a s, l.length = a
  | 0, _, l, hl => by
    rw [transcripts, mem_singleton] at hl
    rw [hl]; rfl
  | a+1, s, l, hl => by
    rw [transcripts, mem_biUnion] at hl
    obtain ⟨b, _, hl⟩ := hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    rw [List.length_cons, transcripts_length opts next a _ l' hl']

/-- **At least `F^a` transcripts** when every reachable state has at least `F` options. -/
theorem transcripts_card (opts : σ → Finset β) (next : σ → β → σ) {F : ℝ} (hF : 0 ≤ F)
    (Inv : σ → Prop) (hopts : ∀ s, Inv s → F ≤ ((opts s).card : ℝ))
    (hnext : ∀ s b, Inv s → b ∈ opts s → Inv (next s b)) :
    ∀ (a : ℕ) (s : σ), Inv s → F ^ a ≤ ((transcripts opts next a s).card : ℝ)
  | 0, _, _ => by simp [transcripts]
  | a+1, s, hs => by
    rw [transcripts, card_biUnion]
    · have h1 : ∀ b ∈ opts s, F ^ a ≤
          (((transcripts opts next a (next s b)).image (List.cons b)).card : ℝ) := by
        intro b hb
        rw [card_image_of_injective _ (List.cons_injective)]
        exact transcripts_card opts next hF Inv hopts hnext a _ (hnext s b hs hb)
      push_cast
      calc F ^ (a+1) = F * F ^ a := by ring
        _ ≤ ((opts s).card : ℝ) * F ^ a :=
          mul_le_mul_of_nonneg_right (hopts s hs) (pow_nonneg hF a)
        _ = ∑ _b ∈ opts s, F ^ a := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum h1
    · intro b _ b' _ hbb
      rw [Function.onFun, disjoint_left]
      intro l hl hl'
      obtain ⟨l1, _, rfl⟩ := mem_image.mp hl
      obtain ⟨l2, _, h2⟩ := mem_image.mp hl'
      exact hbb (List.cons_eq_cons.mp h2).1.symm

/-- **H-fict with `F = n/3`**: sequential partner choices, each among the free labels `Fr s`
outside the prior union's neighbours `D₁ s`, the current `C`'s neighbours `D₂ s` and the
used labels `D₃ s`, under the hypotheses of `partner_choices` at every reachable state. -/
theorem fict_card (Fr D₁ D₂ D₃ : σ → Finset β) (next : σ → β → σ) {n : ℝ} (hn : 0 ≤ n)
    (Inv : σ → Prop)
    (hFr : ∀ s, Inv s → n ≤ ((Fr s).card : ℝ))
    (h1 : ∀ s, Inv s → (((Fr s) ∩ D₁ s).card : ℝ) < n/4)
    (h2 : ∀ s, Inv s → (((Fr s) ∩ D₂ s).card : ℝ) < n/4)
    (h3 : ∀ s, Inv s → ((D₃ s).card : ℝ) ≤ n/6)
    (hnext : ∀ s b, Inv s → b ∈ Fr s \ (D₁ s ∪ D₂ s ∪ D₃ s) → Inv (next s b))
    (a : ℕ) (s : σ) (hs : Inv s) :
    (n/3) ^ a ≤
      ((transcripts (fun s => Fr s \ (D₁ s ∪ D₂ s ∪ D₃ s)) next a s).card : ℝ) :=
  transcripts_card _ next (by positivity) Inv
    (fun s hs => partner_choices (Fr s) (D₁ s) (D₂ s) (D₃ s) (hFr s hs) (h1 s hs) (h2 s hs)
      (h3 s hs)) hnext a s hs

end TheoremP.Mobius.Deferred
