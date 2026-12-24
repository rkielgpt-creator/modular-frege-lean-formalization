module

public import TheoremP.D9Steps
public import TheoremP.D9TreeSide

@[expose] public section

/-!
# The fictitious steps of the decoder against the common state `CState`

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: F once built.

* `TreeSide.ofCState`: the `TreeSide` whose `fictSet` is the `CState` transcripts
  (`transcripts CState.opts CState.next (len ρ T) (st ρ T)`). It is abstract in the state map `st`,
  so it survives changes to how the state is read off the path (`s₀` or a variant that skips
  centers already covered). For the third seat's map take `st ρ T := s₀ family log used₀`.
* `pairEdge_of_opp`: a label on the opposite side gives an edge.
* `fict_decode_cstate`: two `CState` transcripts whose fictitious edges `pairEdge ws[i] l[i]` all
  lie in a matching `ρ′` are equal. The only hypothesis on the state is that the i-th slot's
  free labels lie in `opp ws[i]`, which `s₀` satisfies with `ws = centersAux`.
-/

namespace TheoremP.Mobius.Deferred
open Finset Matching TheoremP.Mobius.Stage

variable {m n : ℕ}

/-- The `TreeSide` with the common state's transcripts as fictitious choices. -/
def TreeSide.ofCState {γ β : Type} {a c : ℕ} [DecidableEq β]
    (order : γ → Finset (E a c) → List (E a c)) (tag : γ → Finset (E a c) → E a c → Fin 4 × Bool)
    (st : γ → Finset (E a c) → CState β) (len : γ → Finset (E a c) → ℕ) : TreeSide γ a c β :=
  ⟨order, tag, fun ρ T => transcripts CState.opts CState.next (len ρ T) (st ρ T)⟩

lemma pairEdge_of_opp {w b : Vtx m n} (h : b ∈ opp w) : ∃ e, pairEdge w b = some e := by
  rcases w with v | c <;> simp [opp] at h <;> obtain ⟨x, rfl⟩ := h <;> simp [pairEdge]

/-- **The fictitious choices are read off `ρ′`, for `CState` transcripts.** -/
theorem fict_decode_cstate {ρ' : Finset (E m n)} (hm : IsMatching ρ') (s : CState (Vtx m n))
    (a : ℕ) (ws : List (Vtx m n)) (hws : ws.length = a)
    (hopp : ∀ i (h1 : i < (s.slots.take a).length) (h2 : i < ws.length),
      ((s.slots.take a)[i]).1 ⊆ opp ws[i])
    {l l' : List (Vtx m n)} (hl : l ∈ transcripts CState.opts CState.next a s)
    (hl' : l' ∈ transcripts CState.opts CState.next a s)
    (hρ : ∀ i (hi : i < ws.length) (hi' : i < l.length) e, pairEdge ws[i] l[i] = some e → e ∈ ρ')
    (hρ' : ∀ i (hi : i < ws.length) (hi' : i < l'.length) e,
      pairEdge ws[i] l'[i] = some e → e ∈ ρ') : l = l' := by
  have hla := transcripts_length CState.opts CState.next a s l hl
  have hla' := transcripts_length CState.opts CState.next a s l' hl'
  obtain ⟨-, -, hF⟩ := cstate_fresh a s l hl
  obtain ⟨-, -, hF'⟩ := cstate_fresh a s l' hl'
  have hL := List.forall₂_iff_get.1 hF
  have hL' := List.forall₂_iff_get.1 hF'
  refine fict_decode_vtx hm ws (by omega) (by omega) (fun i hi => ?_) (fun i hi => ?_)
  · have hmem := (hL.2 i (by omega) (by omega)).1
    obtain ⟨e, he⟩ := pairEdge_of_opp (hopp i (by omega) hi (by simpa using hmem))
    exact ⟨e, hρ i hi (by omega) e he, he⟩
  · have hmem := (hL'.2 i (by omega) (by omega)).1
    obtain ⟨e, he⟩ := pairEdge_of_opp (hopp i (by omega) hi (by simpa using hmem))
    exact ⟨e, hρ' i hi (by omega) e he, he⟩

/-- The slots of `slotsAux` have free labels `opp` of their centers. -/
lemma slots_opp (family : List (Term m n)) :
    ∀ (l : List (Step m n)) (U C : Finset (E m n)),
      (slotsAux family l U C).map (·.1) = (centersAux l).map opp
  | [], _, _ => rfl
  | s :: l, U, C => by
    cases s <;> simp [slotsAux, centersAux, slots_opp family l]

/-- `s₀` satisfies the hypothesis `hopp` of `fict_decode_cstate` with `ws = centersAux`. -/
lemma s₀_opp (family : List (Term m n)) (log : List (Step m n)) (used₀ : Finset (Vtx m n))
    (a : ℕ) : ∀ i (h1 : i < ((s₀ family log used₀).slots.take a).length)
      (h2 : i < (centersAux log.reverse).length),
      (((s₀ family log used₀).slots.take a)[i]).1 ⊆ opp (centersAux log.reverse)[i] := by
  intro i h1 h2
  have h := congrArg (fun L => L[i]?) (slots_opp family log.reverse ∅ ∅)
  simp only [List.getElem?_map] at h
  have hi : i < (slotsAux family log.reverse ∅ ∅).length := by
    simp [s₀] at h1; omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h2] at h
  simp only [Option.map_some, Option.some.injEq] at h
  simp only [s₀, List.getElem_take]
  rw [h]

end TheoremP.Mobius.Deferred
