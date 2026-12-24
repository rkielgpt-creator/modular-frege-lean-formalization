module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.List.Basic
public import TheoremP.Matching

@[expose] public section

/-!
# H-inj: injectivity of the decoder's code, reduced to step-by-step decoding

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: F once built.

Prior art checked (22 Dec, 21:36 UTC): on main, on the constants seat's head
(`claude/project-thread-negpyq`, `D9Decoder.lean`, where H-inj is the field `hinj` of
`DecoderCode` and D6 is listed open) and on the third seat's head
(`claude/project-thread-k429ah`, `D9Fict.lean`, H-fict) no lemma proves `hinj` or reduces it.

`MixedSwitching.md`'s decoder re-runs the encoder: from the output `(ρ′, word)` and the
steps decoded so far it finds the next step (which term, which edges, which fictitious
choice). The lemmas below give the formal form of that argument.

* `prefix_decoder_inj`: a set `Z` of step lists, an output map `out` and a decoder `dec` with
  `dec (out l) (l.take i) = some l[i]` for every `i < |l|` and `dec (out l) l = none`. Then
  `out` is injective on `Z`. No length hypothesis is needed: the `none` marks the end.
* `injOn_of_transcript`: the form of `DecoderCode.hinj`. Suppose `tr` sends each code input
  `y = ((ρ, T), choices)` to its step list, `tr` is injective on the inputs (the steps
  determine `(ρ, T)` and the choices), `enc = out ∘ tr`, and `dec` decodes `out` step by step
  on the transcripts. Then `enc` is injective on the inputs.

* `fict_decode`: the fictitious-choice step. Once the decoder knows the rows `todo` (the
  constants seat's `FictState.todo`), a choice list `l : List (Fin n)` with every
  `(todo[i], l[i])` in the matching `ρ′` is determined by `ρ′`. Two such lists are equal,
  because a matching has one edge per row. `fict_choices_injOn` is the same as `Set.InjOn`,
  for any fixed output `ρ′`.

What remains for H-inj in the tree: the step list of the actual decoder, and the proof that
each step is recovered. That proof is D3–D5 in tree form (the true candidate passes, a wrong
earlier candidate is marked, and partners and residual edges are found in the stage's list).
-/

namespace TheoremP.Mobius.Deferred

variable {β O : Type}

/-- Two step lists with the same output and a common prefix agree on the rest. -/
lemma prefix_decoder_aux (out : List β → O) (dec : O → List β → Option β)
    {l l' : List β}
    (hdec : ∀ i (h : i < l.length), dec (out l) (l.take i) = some l[i])
    (hend : dec (out l) l = none)
    (hdec' : ∀ i (h : i < l'.length), dec (out l') (l'.take i) = some l'[i])
    (hend' : dec (out l') l' = none) (ho : out l = out l') :
    ∀ (r pre r' : List β), l = pre ++ r → l' = pre ++ r' → r = r' := by
  intro r
  induction r with
  | nil =>
    intro pre r' hl hl'
    cases r' with
    | nil => rfl
    | cons b' rs' =>
      exfalso
      have h1 : dec (out l) pre = none := by
        have e : pre = l := by simp [hl]
        rw [e]; exact hend
      have h2 := hdec' pre.length (by rw [hl']; simp)
      have ht : l'.take pre.length = pre := by rw [hl']; simp
      rw [ht, ← ho, h1] at h2
      exact absurd h2 (by simp)
  | cons b rs ih =>
    intro pre r' hl hl'
    have h1 := hdec pre.length (by rw [hl]; simp)
    have ht : l.take pre.length = pre := by rw [hl]; simp
    rw [ht] at h1
    have hb : l[pre.length]'(by rw [hl]; simp) = b := by simp [hl]
    rw [hb] at h1
    cases r' with
    | nil =>
      exfalso
      have h2 : dec (out l') pre = none := by
        have e : pre = l' := by simp [hl']
        rw [e]; exact hend'
      rw [← ho, h1] at h2
      exact absurd h2 (by simp)
    | cons b' rs' =>
      have h2 := hdec' pre.length (by rw [hl']; simp)
      have ht' : l'.take pre.length = pre := by rw [hl']; simp
      rw [ht'] at h2
      have hb' : l'[pre.length]'(by rw [hl']; simp) = b' := by simp [hl']
      rw [hb', ← ho, h1, Option.some.injEq] at h2
      subst h2
      rw [ih (pre ++ [b]) rs' (by simp [hl]) (by simp [hl'])]

/-- **Step-by-step decoding gives injectivity.** -/
theorem prefix_decoder_inj (Z : Set (List β)) (out : List β → O) (dec : O → List β → Option β)
    (hdec : ∀ l ∈ Z, ∀ i (h : i < l.length), dec (out l) (l.take i) = some l[i])
    (hend : ∀ l ∈ Z, dec (out l) l = none) : Set.InjOn out Z := by
  intro l hl l' hl' ho
  have := prefix_decoder_aux out dec (hdec l hl) (hend l hl) (hdec' := hdec l' hl')
    (hend l' hl') ho l [] l' rfl rfl
  exact this

/-- **H-inj from a transcript.** The form of `DecoderCode.hinj` (`Set.InjOn enc ↑Y`). -/
theorem injOn_of_transcript {Y : Type} (Ys : Set Y) (enc : Y → O) (tr : Y → List β)
    (htr : Set.InjOn tr Ys) (out : List β → O) (henc : ∀ y ∈ Ys, enc y = out (tr y))
    (dec : O → List β → Option β)
    (hdec : ∀ y ∈ Ys, ∀ i (h : i < (tr y).length),
      dec (out (tr y)) ((tr y).take i) = some (tr y)[i])
    (hend : ∀ y ∈ Ys, dec (out (tr y)) (tr y) = none) : Set.InjOn enc Ys := by
  intro y hy y' hy' he
  apply htr hy hy'
  refine prefix_decoder_inj (tr '' Ys) out dec ?_ ?_ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact hdec z hz
  · rintro _ ⟨z, hz, rfl⟩; exact hend z hz
  · rw [← henc y hy, ← henc y' hy', he]

section Fict
open Matching
variable {m n : ℕ}

/-- **The fictitious choices are read off `ρ′`.** -/
theorem fict_decode {ρ' : Finset (E m n)} (hm : IsMatching ρ') (todo : List (Fin m))
    {l l' : List (Fin n)} (hl : l.length = todo.length) (hl' : l'.length = todo.length)
    (h : ∀ i (hi : i < todo.length), (todo[i], l[i]'(by omega)) ∈ ρ')
    (h' : ∀ i (hi : i < todo.length), (todo[i], l'[i]'(by omega)) ∈ ρ') : l = l' :=
  List.ext_getElem (hl.trans hl'.symm) fun i h1 _ =>
    (hm _ (h i (by omega)) _ (h' i (by omega))).1 rfl

/-- The same as `Set.InjOn`: on the choice lists placed in a fixed matching `ρ′`, the map to
`ρ′` is injective. In the code, this is the fictitious part of `enc` once `(ρ, T)` and with
it `todo` are decoded. -/
theorem fict_choices_injOn {ρ' : Finset (E m n)} (hm : IsMatching ρ') (todo : List (Fin m)) :
    Set.InjOn (fun _ : List (Fin n) => ρ') {l | ∃ hl : l.length = todo.length,
      ∀ i (hi : i < todo.length), (todo[i], l[i]'(by omega)) ∈ ρ'} := by
  rintro l ⟨hl, h⟩ l' ⟨hl', h'⟩ -
  exact fict_decode hm todo hl hl' h h'

/-- `fict_decode` in the third seat's form (`D9FictLayer`): the fictitious edges are
`todo.zip l`, and they lie in `ρ′`. -/
theorem fict_decode_zip {ρ' : Finset (E m n)} (hm : IsMatching ρ') (todo : List (Fin m))
    {l l' : List (Fin n)} (hl : l.length = todo.length) (hl' : l'.length = todo.length)
    (h : ∀ e ∈ todo.zip l, e ∈ ρ') (h' : ∀ e ∈ todo.zip l', e ∈ ρ') : l = l' := by
  refine fict_decode hm todo hl hl' (fun i hi => h _ ?_) (fun i hi => h' _ ?_)
  · have := List.getElem_mem (l := todo.zip l) (n := i) (by simp [hl]; omega)
    simpa [List.getElem_zip] using this
  · have := List.getElem_mem (l := todo.zip l') (n := i) (by simp [hl']; omega)
    simpa [List.getElem_zip] using this

/-- The edge between a center and a label on the opposite side (`none` on the same side). -/
def pairEdge : Vtx m n → Vtx m n → Option (E m n)
  | .inl v, .inr c => some (v, c)
  | .inr c, .inl v => some (v, c)
  | _, _ => none

/-- A matching has at most one edge at a center: the label is determined. -/
lemma pairEdge_unique {ρ' : Finset (E m n)} (hm : IsMatching ρ') {w b b' : Vtx m n}
    {e e' : E m n} (h : pairEdge w b = some e) (h' : pairEdge w b' = some e')
    (he : e ∈ ρ') (he' : e' ∈ ρ') : b = b' := by
  rcases w with v | c <;> rcases b with v1 | c1 <;> rcases b' with v2 | c2 <;>
    simp [pairEdge] at h h' <;> subst h <;> subst h'
  · have := (hm _ he _ he').1 rfl; simp at this; rw [this]
  · have := (hm _ he _ he').2 rfl; simp at this; rw [this]

/-- **The fictitious choices for centers on either side** (labels `Vtx m n`, the third seat's
convention): the `i`-th label is decoded against the `i`-th center. -/
theorem fict_decode_vtx {ρ' : Finset (E m n)} (hm : IsMatching ρ') (ws : List (Vtx m n))
    {l l' : List (Vtx m n)} (hl : l.length = ws.length) (hl' : l'.length = ws.length)
    (h : ∀ i (hi : i < ws.length), ∃ e ∈ ρ', pairEdge ws[i] (l[i]'(by omega)) = some e)
    (h' : ∀ i (hi : i < ws.length), ∃ e ∈ ρ', pairEdge ws[i] (l'[i]'(by omega)) = some e) :
    l = l' :=
  List.ext_getElem (hl.trans hl'.symm) fun i h1 _ => by
    obtain ⟨e, he, hpe⟩ := h i (by omega)
    obtain ⟨e', he', hpe'⟩ := h' i (by omega)
    exact pairEdge_unique hm hpe hpe' he he'

end Fict

end TheoremP.Mobius.Deferred
