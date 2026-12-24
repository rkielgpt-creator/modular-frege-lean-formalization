module

public import TheoremP.D9Fict

@[expose] public section

/-!
# PROPOSAL: a per-center state for the fictitious choices of the decoder

**A proposal for the constants seat and the second Lean seat to accept or amend.**  It
differs from `FictState` (`D9FictState`) in two points taken from the hand proof
(`MixedSwitching.md`, "Supports and weighted encoding", l. 89):

1. each pending center carries **its own** pair `(D₁, D₂)`: the neighbours of that center in
   the prior union *as it stood before the center's block*, and in the `C(J)` of the center's
   own stage.  The `n/4` bounds come from saturation at that time; they are not available for
   one final union shared by all centers;
2. the labels are an abstract type `β`, so a center may be a row or a column (the queries
   return vertices of either side); take `β` to be the opposite side, or the vertex type.

State: `slots` (one `(D₁, D₂)` per pending center, in order) and `used` (labels no longer
available: endpoints of `T`, `E`, earlier partners).  `Fr` is the fixed set of labels free in
`ρ`.  Options at a state: `Fr \\ (D₁ ∪ D₂ ∪ used)` for the first slot; choosing `b` drops the
slot and adds `b` to `used`.  Invariant with `a` slots left (`DState.Inv`): `n ≤ |Fr|`; each
pending slot has `|Fr ∩ D₁| < n/4`, `|Fr ∩ D₂| < n/4`; `|used| + a ≤ n/6`.

* `transcripts_card'`: `transcripts_card` with an invariant indexed by the remaining steps.
* `dstate_fict`: **H-fict**: `(n/3)^a ≤` the number of transcripts.
* `dstate_fresh`: every transcript has no repeated label, lies in `Fr` and avoids the
  starting `used` (the partner half of the freshness that H-layer needs).

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Deferred
open Finset Classical

variable {σ β : Type} [DecidableEq β]

/-- `transcripts_card` with the invariant indexed by the number of remaining steps. -/
theorem transcripts_card' (opts : σ → Finset β) (next : σ → β → σ) {F : ℝ} (hF : 0 ≤ F)
    (Inv : ℕ → σ → Prop) (hopts : ∀ a s, Inv (a+1) s → F ≤ ((opts s).card : ℝ))
    (hnext : ∀ a s b, Inv (a+1) s → b ∈ opts s → Inv a (next s b)) :
    ∀ (a : ℕ) (s : σ), Inv a s → F ^ a ≤ ((transcripts opts next a s).card : ℝ)
  | 0, _, _ => by simp [transcripts]
  | a+1, s, hs => by
    rw [transcripts, card_biUnion]
    · have h1 : ∀ b ∈ opts s, F ^ a ≤
          (((transcripts opts next a (next s b)).image (List.cons b)).card : ℝ) := by
        intro b hb
        rw [card_image_of_injective _ (List.cons_injective)]
        exact transcripts_card' opts next hF Inv hopts hnext a _ (hnext a s b hs hb)
      push_cast
      calc F ^ (a+1) = F * F ^ a := by ring
        _ ≤ ((opts s).card : ℝ) * F ^ a :=
          mul_le_mul_of_nonneg_right (hopts a s hs) (pow_nonneg hF a)
        _ = ∑ _b ∈ opts s, F ^ a := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum h1
    · intro b _ b' _ hbb
      rw [Function.onFun, disjoint_left]
      intro l hl hl'
      obtain ⟨l1, _, rfl⟩ := mem_image.mp hl
      obtain ⟨l2, _, h2⟩ := mem_image.mp hl'
      exact hbb (List.cons_eq_cons.mp h2).1.symm

/-- **Proposed decoder state** for the fictitious choices of one pair `(ρ, T)`. -/
structure DState (β : Type) where
  /-- pending centers: (neighbours in the prior union, neighbours in the stage's `C(J)`) -/
  slots : List (Finset β × Finset β)
  /-- labels no longer available -/
  used : Finset β

/-- The options at a state: free labels outside the first slot's two sets and `used`. -/
def DState.opts (Fr : Finset β) (s : DState β) : Finset β :=
  match s.slots with
  | [] => ∅
  | d :: _ => Fr \ (d.1 ∪ d.2 ∪ s.used)

/-- Choosing `b`: drop the slot, mark `b` used. -/
def DState.next (s : DState β) (b : β) : DState β := ⟨s.slots.tail, insert b s.used⟩

/-- The invariant with `a` slots left. -/
def DState.Inv (Fr : Finset β) (n : ℝ) (a : ℕ) (s : DState β) : Prop :=
  s.slots.length = a ∧ n ≤ (Fr.card : ℝ) ∧
    (∀ d ∈ s.slots, ((Fr ∩ d.1).card : ℝ) < n/4 ∧ ((Fr ∩ d.2).card : ℝ) < n/4) ∧
    (s.used.card : ℝ) + a ≤ n/6

/-- **H-fict for the proposed state.** -/
theorem dstate_fict (Fr : Finset β) {n : ℝ} (hn : 0 ≤ n) (a : ℕ) (s : DState β)
    (hs : DState.Inv Fr n a s) :
    (n/3) ^ a ≤ ((transcripts (DState.opts Fr) DState.next a s).card : ℝ) := by
  refine transcripts_card' _ _ (by positivity) (DState.Inv Fr n) ?_ ?_ a s hs
  · rintro a ⟨slots, used⟩ ⟨hlen, hFr, hsl, hu⟩
    cases slots with
    | nil => simp at hlen
    | cons d rest =>
      have hd := hsl d (List.mem_cons_self ..)
      have hu' : (used.card : ℝ) ≤ n/6 := by
        push_cast at hu
        have : (0:ℝ) ≤ (a:ℝ) + 1 := by positivity
        linarith
      exact partner_choices Fr d.1 d.2 used hFr hd.1 hd.2 hu'
  · rintro a ⟨slots, used⟩ b ⟨hlen, hFr, hsl, hu⟩ _
    cases slots with
    | nil => simp at hlen
    | cons d rest =>
      refine ⟨by simpa [DState.next] using hlen, hFr,
        fun d' hd' => hsl d' (List.mem_cons_of_mem _ hd'), ?_⟩
      have hc : ((insert b used).card : ℝ) ≤ (used.card : ℝ) + 1 := by
        exact_mod_cast card_insert_le b used
      push_cast at hu
      show ((insert b used).card : ℝ) + a ≤ n/6
      linarith

/-- **Freshness**: a transcript has no repeated label, stays in `Fr`, and avoids the labels
used at the start. -/
theorem dstate_fresh (Fr : Finset β) :
    ∀ (a : ℕ) (s : DState β), ∀ l ∈ transcripts (DState.opts Fr) DState.next a s,
      l.Nodup ∧ ∀ b ∈ l, b ∈ Fr ∧ b ∉ s.used
  | 0, _, l, hl => by
    rw [transcripts, mem_singleton] at hl
    subst hl
    exact ⟨List.nodup_nil, fun b hb => by simp at hb⟩
  | a+1, s, l, hl => by
    rw [transcripts, mem_biUnion] at hl
    obtain ⟨b, hb, hl⟩ := hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨hnd, hin⟩ := dstate_fresh Fr a (s.next b) l' hl'
    have hbFr : b ∈ Fr ∧ b ∉ s.used := by
      obtain ⟨slots, used⟩ := s
      cases slots with
      | nil => simp [DState.opts] at hb
      | cons d rest =>
        simp only [DState.opts, mem_sdiff, mem_union, not_or] at hb
        exact ⟨hb.1, hb.2.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hbl => (hin b hbl).2 (mem_insert_self b _), hnd⟩, ?_⟩
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hbFr
    · exact ⟨(hin b' hb').1, fun h => (hin b' hb').2 (mem_insert_of_mem h)⟩

/-! ## Amendment: each center with its own free-label set (`CState`)

`DState` above keeps one free-label set `Fr` for all centers; it is the version the constants
seat's `D9Item2` uses and is left unchanged.  Centers lie on either side of the board and
their partners on the opposite side, so the free labels depend on the center.  `CState` is
`DState` with slots `(Fr, D₁, D₂)`; `cstate_fict` and `cstate_fresh` are the same statements.
`DState` is the special case of equal `Fr` in every slot. -/

/-- **Per-center free labels** (amendment of `DState`): the state for the fictitious choices of one pair `(ρ, T)`. -/
structure CState (β : Type) where
  /-- pending centers, in order: (labels free for this center, its neighbours in the prior
  union, its neighbours in the stage's `C(J)`) -/
  slots : List (Finset β × Finset β × Finset β)
  /-- labels no longer available -/
  used : Finset β

/-- The options at a state: the first slot's free labels outside its two sets and `used`. -/
def CState.opts (s : CState β) : Finset β :=
  match s.slots with
  | [] => ∅
  | d :: _ => d.1 \ (d.2.1 ∪ d.2.2 ∪ s.used)

/-- Choosing `b`: drop the slot, mark `b` used. -/
def CState.next (s : CState β) (b : β) : CState β := ⟨s.slots.tail, insert b s.used⟩

/-- The invariant with `a` slots left. -/
def CState.Inv (n : ℝ) (a : ℕ) (s : CState β) : Prop :=
  s.slots.length = a ∧
    (∀ d ∈ s.slots, n ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n/4 ∧
      ((d.1 ∩ d.2.2).card : ℝ) < n/4) ∧
    (s.used.card : ℝ) + a ≤ n/6

/-- **H-fict for the proposed state.** -/
theorem cstate_fict {n : ℝ} (hn : 0 ≤ n) (a : ℕ) (s : CState β)
    (hs : CState.Inv n a s) :
    (n/3) ^ a ≤ ((transcripts CState.opts CState.next a s).card : ℝ) := by
  refine transcripts_card' _ _ (by positivity) (CState.Inv n) ?_ ?_ a s hs
  · rintro a ⟨slots, used⟩ ⟨hlen, hsl, hu⟩
    cases slots with
    | nil => simp at hlen
    | cons d rest =>
      have hd := hsl d (List.mem_cons_self ..)
      have hu' : (used.card : ℝ) ≤ n/6 := by
        push_cast at hu
        have : (0:ℝ) ≤ (a:ℝ) + 1 := by positivity
        linarith
      exact partner_choices d.1 d.2.1 d.2.2 used hd.1 hd.2.1 hd.2.2 hu'
  · rintro a ⟨slots, used⟩ b ⟨hlen, hsl, hu⟩ _
    cases slots with
    | nil => simp at hlen
    | cons d rest =>
      refine ⟨by simpa [CState.next] using hlen,
        fun d' hd' => hsl d' (List.mem_cons_of_mem _ hd'), ?_⟩
      have hc : ((insert b used).card : ℝ) ≤ (used.card : ℝ) + 1 := by
        exact_mod_cast card_insert_le b used
      push_cast at hu
      show ((insert b used).card : ℝ) + a ≤ n/6
      linarith

/-- **Freshness**: a transcript has no repeated label, avoids the labels used at the start,
and its `i`-th label is free for the `i`-th center and outside that center's two sets. -/
theorem cstate_fresh :
    ∀ (a : ℕ) (s : CState β), ∀ l ∈ transcripts CState.opts CState.next a s,
      l.Nodup ∧ (∀ b ∈ l, b ∉ s.used) ∧
        List.Forall₂ (fun (d : Finset β × Finset β × Finset β) b =>
          b ∈ d.1 ∧ b ∉ d.2.1 ∧ b ∉ d.2.2) (s.slots.take a) l
  | 0, _, l, hl => by
    rw [transcripts, mem_singleton] at hl
    subst hl
    exact ⟨List.nodup_nil, fun b hb => by simp at hb, by simp⟩
  | a+1, s, l, hl => by
    rw [transcripts, mem_biUnion] at hl
    obtain ⟨b, hb, hl⟩ := hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨hnd, hin, hf2⟩ := cstate_fresh a (s.next b) l' hl'
    obtain ⟨slots, used⟩ := s
    cases slots with
    | nil => simp [CState.opts] at hb
    | cons d rest =>
      simp only [CState.opts, mem_sdiff, mem_union, not_or] at hb
      refine ⟨List.nodup_cons.mpr ⟨fun hbl => hin b hbl (mem_insert_self b _), hnd⟩, ?_, ?_⟩
      · intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hb.2.2
        · exact fun h => hin b' hb' (mem_insert_of_mem h)
      · rw [List.take_succ_cons]
        exact List.Forall₂.cons ⟨hb.1, hb.2.1.1, hb.2.1.2⟩ hf2

end TheoremP.Mobius.Deferred
