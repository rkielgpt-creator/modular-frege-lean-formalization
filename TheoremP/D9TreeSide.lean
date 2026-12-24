module

public import TheoremP.D9DecoderState
public import TheoremP.D9Stage

@[expose] public section

/-!
# The tree side of H-fict: the starting state `s₀` of a witness path (PROPOSAL)

For a pair `(ρ, T)` the decoder fixes one witness path of the stage tree; everything here is
read off that path's log (`State.log`, most recent step first) and the family.  The tree
lives on the restricted board, whose vertices are the `ρ`-free ones, so "free under `ρ`" is
no condition here.  Labels are vertices, `β = Vtx m n`.

* `opp w`: the vertices on the side opposite to `w` (the possible partners of a center `w`);
  `opp_card`.
* `nbr X w`: the neighbours of `w` in an edge set `X`; `nbr_card` (the degree of `w` in `X`),
  `nbr_sub_opp`.
* `slotsAux family steps U C`: reading the steps in chronological order with the prior union
  `U` and the current diffuse part `C`: a `stage i` step moves `C` into `U` and loads
  `C(family[i])`; a class-query answer `star w e` emits the slot
  `(opp w, nbr U w, nbr C w)`; every other step is skipped.  (Saturation answers `sat w e`
  are the exceptional answers, counted by `e`, and get no fictitious partner.)
* `centersAux`: the centers of the emitted slots, in the same order; `slots_length`.
* `s₀ family log used₀`: the `CState` with those slots and the starting `used₀` (to be the
  centers, the endpoints of `T` and of `E`).
* `s₀_inv`: `CState.Inv n a (s₀ …)` from: `n ≤ |opp w|` at every center, the two degree
  bounds `< n/4` at every emitted slot (a hypothesis here: saturation), and
  `|used₀| + a ≤ n/6`.

**Proposal** for the constants seat and the second Lean seat to accept or amend: the order of
the centers is the path's order, not yet "sequentially covering the selected vertices and
skipping any already covered by another answer" (MixedSwitching l. 89); a center covered by
an earlier answer of the same block still gets a slot here.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n : ℕ}

/-- The side opposite to `w`. -/
def opp : Vtx m n → Finset (Vtx m n)
  | .inl _ => univ.image Sum.inr
  | .inr _ => univ.image Sum.inl

/-- The neighbours of `w` in `X`. -/
def nbr (X : Finset (E m n)) : Vtx m n → Finset (Vtx m n)
  | .inl r => (univ.filter fun c => (r, c) ∈ X).image Sum.inr
  | .inr c => (univ.filter fun r => (r, c) ∈ X).image Sum.inl

lemma nbr_sub_opp (X : Finset (E m n)) (w : Vtx m n) : nbr X w ⊆ opp w := by
  cases w <;> exact image_subset_image (filter_subset _ _)

lemma opp_card_inl (r : Fin m) : (opp (m := m) (n := n) (.inl r)).card = n := by
  rw [opp, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]

lemma opp_card_inr (c : Fin n) : (opp (m := m) (n := n) (.inr c)).card = m := by
  rw [opp, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

/-- `opp w ∩ nbr X w` is `nbr X w`: its size is the degree of `w` in `X`. -/
lemma opp_inter_nbr (X : Finset (E m n)) (w : Vtx m n) : opp w ∩ nbr X w = nbr X w :=
  inter_eq_right.mpr (nbr_sub_opp X w)

abbrev Slot (m n : ℕ) := Finset (Vtx m n) × Finset (Vtx m n) × Finset (Vtx m n)

/-- The slots of a path, steps in chronological order. -/
def slotsAux (family : List (Term m n)) :
    List (Step m n) → Finset (E m n) → Finset (E m n) → List (Slot m n)
  | [], _, _ => []
  | .stage i :: l, U, C => slotsAux family l (U ∪ C) ((family[i]?.map (·.C)).getD ∅)
  | .star w _ :: l, U, C => (opp w, nbr U w, nbr C w) :: slotsAux family l U C
  | .commit _ :: l, U, C => slotsAux family l U C
  | .sat _ _ :: l, U, C => slotsAux family l U C
  | .present _ :: l, U, C => slotsAux family l U C
  | .absent _ :: l, U, C => slotsAux family l U C
  | .force _ :: l, U, C => slotsAux family l U C
  | .cut _ _ :: l, U, C => slotsAux family l U C

/-- The centers of the slots, in the same order. -/
def centersAux : List (Step m n) → List (Vtx m n)
  | [] => []
  | .star w _ :: l => w :: centersAux l
  | .stage _ :: l => centersAux l
  | .commit _ :: l => centersAux l
  | .sat _ _ :: l => centersAux l
  | .present _ :: l => centersAux l
  | .absent _ :: l => centersAux l
  | .force _ :: l => centersAux l
  | .cut _ _ :: l => centersAux l

lemma slots_length (family : List (Term m n)) :
    ∀ (l : List (Step m n)) (U C : Finset (E m n)),
      (slotsAux family l U C).length = (centersAux l).length
  | [], _, _ => rfl
  | s :: l, U, C => by
    cases s <;> simp [slotsAux, centersAux, slots_length family l]

/-- **The starting state of a witness path** (log most recent first). -/
def s₀ (family : List (Term m n)) (log : List (Step m n)) (used₀ : Finset (Vtx m n)) :
    CState (Vtx m n) :=
  ⟨slotsAux family log.reverse ∅ ∅, used₀⟩

/-- **The invariant at the start**, from the degree bounds at the emitted slots. -/
theorem s₀_inv (family : List (Term m n)) (log : List (Step m n)) (used₀ : Finset (Vtx m n))
    {n' : ℝ}
    (hsl : ∀ d ∈ slotsAux family log.reverse ∅ ∅, n' ≤ (d.1.card : ℝ) ∧
      ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hu : (used₀.card : ℝ) + (centersAux log.reverse).length ≤ n'/6) :
    CState.Inv n' (centersAux log.reverse).length (s₀ family log used₀) :=
  ⟨slots_length family _ _ _, hsl, hu⟩

end TheoremP.Mobius.Stage
