module

public import TheoremP.D9MarkIdentify
public import TheoremP.D9SupportFam

@[expose] public section

/-!
# Fictitious edges are not actual dense edges (`hFi` of `identify_marked`)

Prior art checked (23 Dec, 00:35 UTC): `D9MarkIdentify.identify_marked` takes
`Disjoint Fi (denseD Eset U Pst seg)` as a hypothesis. `D9MarkExtra.fict_avoid_stage` (constant
seat) proves the companion `Fi ∩ C(J) = ∅` from the slots. `D9DecoderState.cstate_fresh` gives
that every label avoids the starting `used`. `D9TreeSide.s₀` starts the slots with
`used = used₀`. No lemma for this input exists, and no other seat's file is edited.

The toy check is in `toy-checks/d9_fict_toy.py` (FictDisj lines): 0 violations at every stage, on
up to 418k inputs and on multi-stage runs. With `used₀ = ∅` the stronger form
`fict ∩ P_final = ∅` fails, so `used₀ = ends T` is needed.

The argument (MS l. 89): a fictitious edge is `pairEdge w b`, where `w` is a star center and
`b` its label. The label avoids `used₀ = ends T`. Every `denseD` edge lies in the final `P`, a
matching that also holds the star's answer at `w`, and that answer is an edge of `T`. So every
`denseD` neighbour of `w` is the answer's other end, which is in `ends T`, so it is not `b`.

* `pairEdge_not_mem`: the core step, with `nbr X w ⊆ used`.
* `nbr_sub_ends`: in a matching `P ⊇ X` with an edge of `T` at `w`, `nbr X w ⊆ ends T`.
* `fict_not_mem`: the labels of a transcript started at `used₀` give edges outside `X`, if
  every center's `X`-neighbours lie in `used₀`.
* **`fict_disjoint_denseD`**: `Disjoint Fi (denseD Eset U Pst seg)` for any set `Fi` of
  fictitious edges of the transcript, given the tree facts `denseD ⊆ P`, `IsMatching P`, and a
  `T` edge of `P` at every center (the star's answer).

Left as hypotheses: those three tree facts. `P` is the witness path's final `P`, which holds
`Pst` and the stage's commitments, and the star answers are in `T` (`tagOf`: tag 0).

Written by Claude (Opus 5.5), project thread, account 1, 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n : ℕ}

/-- **The core step.** A label outside `used` gives an edge outside `X` when the center's
`X`-neighbours all lie in `used`. -/
lemma pairEdge_not_mem {X : Finset (E m n)} {used : Finset (Vtx m n)} {w b : Vtx m n}
    {e : E m n} (h : pairEdge w b = some e) (hb : b ∉ used) (hX : nbr X w ⊆ used) : e ∉ X :=
  fun he => hb (hX (mem_nbr_of_pairEdge h he))

/-- In a matching `P ⊇ X` with an edge `f ∈ T` at `w`, every `X`-neighbour of `w` is an end
of `T`. -/
lemma nbr_sub_ends {P T X : Finset (E m n)} (hP : IsMatching P) (hX : X ⊆ P) {w : Vtx m n}
    {f : E m n} (hf : f ∈ P) (hfT : f ∈ T) (hat : At w f) : nbr X w ⊆ ends T := by
  intro v hv
  rcases w with r | c
  · simp only [nbr, mem_image, mem_filter, mem_univ, true_and] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    simp only [At] at hat
    have h2 : (r, c).2 = f.2 := (hP (r, c) (hX hc) f hf).1 (by simp [hat])
    simp only at h2
    subst h2
    exact mem_union_right _ (mem_image.2 ⟨f, hfT, rfl⟩)
  · simp only [nbr, mem_image, mem_filter, mem_univ, true_and] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    simp only [At] at hat
    have h1 : (r, c).1 = f.1 := (hP (r, c) (hX hr) f hf).2 (by simp [hat])
    simp only at h1
    subst h1
    exact mem_union_left _ (mem_image.2 ⟨f, hfT, rfl⟩)

/-- **The transcript's fictitious edges avoid `X`** when every center's `X`-neighbours lie in
the starting `used₀`. -/
theorem fict_not_mem (family : List (Term m n)) (wlog : List (Step m n))
    (used₀ : Finset (Vtx m n)) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next (s₀ family wlog used₀).slots.length
      (s₀ family wlog used₀))
    (X : Finset (E m n))
    (hX : ∀ k (hk : k < (centersAux wlog.reverse).length),
      nbr X ((centersAux wlog.reverse)[k]) ⊆ used₀)
    (k : ℕ) (hk : k < l.length) (e : E m n)
    (he : pairEdge ((centersAux wlog.reverse)[k]'(by
      have := transcripts_length CState.opts CState.next _ _ l hl
      rw [s₀_slots_length] at this; omega)) (l[k]) = some e) :
    e ∉ X := by
  obtain ⟨-, hu, -⟩ := cstate_fresh _ (s₀ family wlog used₀) l hl
  have hla := transcripts_length CState.opts CState.next _ _ l hl
  rw [s₀_slots_length] at hla
  exact pairEdge_not_mem he (hu _ (List.getElem_mem hk)) (hX k (by omega))

/-- **`hFi` of `identify_marked`.** With `used₀ = ends T`, any set `Fi` of fictitious edges of
the transcript is disjoint from `denseD Eset U Pst seg`, given the tree facts: `denseD ⊆ P`,
`P` a matching, and at every center an edge of `P` that lies in `T` (the star's answer). -/
theorem fict_disjoint_denseD (family : List (Term m n)) (wlog : List (Step m n))
    (T : Finset (E m n)) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next (s₀ family wlog (ends T)).slots.length
      (s₀ family wlog (ends T)))
    {Eset U Pst seg P Fi : Finset (E m n)}
    (hD : denseD Eset U Pst seg ⊆ P) (hP : IsMatching P)
    (hstar : ∀ k (hk : k < (centersAux wlog.reverse).length),
      ∃ f ∈ P, f ∈ T ∧ At ((centersAux wlog.reverse)[k]) f)
    (hFi : ∀ e ∈ Fi, ∃ k, ∃ hk : k < l.length,
      pairEdge ((centersAux wlog.reverse)[k]'(by
        have := transcripts_length CState.opts CState.next _ _ l hl
        rw [s₀_slots_length] at this; omega)) (l[k]) = some e) :
    Disjoint Fi (denseD Eset U Pst seg) := by
  rw [disjoint_left]
  intro e he
  obtain ⟨k, hk, hpe⟩ := hFi e he
  refine fict_not_mem family wlog (ends T) hl (denseD Eset U Pst seg) (fun k' hk' => ?_) k hk e hpe
  obtain ⟨f, hf, hfT, hat⟩ := hstar k' hk'
  exact nbr_sub_ends hP hD hf hfT hat

end TheoremP.Mobius.Stage
