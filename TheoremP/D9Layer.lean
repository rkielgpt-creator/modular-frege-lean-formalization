module

public import TheoremP.D9Decoder

@[expose] public section

/-!
# H-layer, set part: `ρ′` lies in the matching layer with exactly `α` more edges

Decoder hypothesis **H-layer** of `DecoderCode` (`D9Decoder`): `ρ′ = ρ ∪ commitments ∪
fictitious edges` is a matching with `α = a + b₀` more edges than `ρ`.  On top of the constants
seat's `union_matching` (D1, set part):

* `union_layer`: `ρ ∈ layer r`, `Y` a matching whose endpoints are free in `ρ`; then
  `ρ ∪ Y ∈ layer (r + |Y|)`.
* `fresh_list`: a list of edges with pairwise distinct rows and pairwise distinct columns is
  duplicate-free and its set is a matching.
* `list_layer`: `ρ ∈ layer r` and such a list `l`, every edge fresh in `ρ`; then
  `ρ ∪ l.toFinset ∈ layer (r + l.length)`.
* `two_lists_layer`: the same for commitments `l₁` (`b₀` of them) followed by fictitious edges
  `l₂` (`a` of them): `ρ′ ∈ layer (r + (l₂.length + l₁.length))`, i.e. `α = a + b₀`.

Not here: that the tree's commitments and the decoder's partners are such lists (fresh
endpoints: D1's tree part, D5), and the word recording `a`.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Switch.DNF

variable {a c : ℕ}

theorem union_layer {r : ℕ} {X Y : Finset (E a c)} (hX : X ∈ layer a c r) (hY : IsMatching Y)
    (hfree : ∀ y ∈ Y, Free X (.inl y.1) ∧ Free X (.inr y.2)) :
    X ∪ Y ∈ layer a c (r + Y.card) := by
  rw [layer, mem_filter] at hX ⊢
  obtain ⟨_, hXm, hXc⟩ := hX
  refine ⟨mem_univ _, union_matching hXm hY hfree, ?_⟩
  have hd : Disjoint X Y := disjoint_left.mpr fun e heX heY => (hfree e heY).1 e heX rfl
  rw [card_union_of_disjoint hd, hXc]

lemma pairwise_all : ∀ {l : List (E a c)},
    l.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2) →
    ∀ e ∈ l, ∀ f ∈ l, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2
  | [], _, e, he, _, _, _ => by simp at he
  | x :: l, hl, e, he, f, hf, hef => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp he with h1 | h1
    · rcases List.mem_cons.mp hf with h2 | h2
      · exact absurd (h1.trans h2.symm) hef
      · rw [h1]; exact hl.1 f h2
    · rcases List.mem_cons.mp hf with h2 | h2
      · rw [h2]
        exact ⟨fun h => (hl.1 e h1).1 h.symm, fun h => (hl.1 e h1).2 h.symm⟩
      · exact pairwise_all hl.2 e h1 f h2 hef

/-- Edges with pairwise distinct rows and columns: no duplicates, and a matching. -/
theorem fresh_list {l : List (E a c)}
    (hl : l.Pairwise fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2) :
    l.Nodup ∧ IsMatching l.toFinset := by
  refine ⟨hl.imp (fun {e f} (h : e.1 ≠ f.1 ∧ e.2 ≠ f.2) (heq : e = f) =>
    h.1 (congrArg Prod.fst heq)), fun e he f hf => ?_⟩
  by_cases hef : e = f
  · subst hef; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have h := pairwise_all hl e (List.mem_toFinset.mp he) f (List.mem_toFinset.mp hf) hef
    exact ⟨fun h1 => absurd h1 h.1, fun h2 => absurd h2 h.2⟩

theorem list_layer {r : ℕ} {X : Finset (E a c)} (hX : X ∈ layer a c r) {l : List (E a c)}
    (hl : l.Pairwise fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2)
    (hfree : ∀ y ∈ l, Free X (.inl y.1) ∧ Free X (.inr y.2)) :
    X ∪ l.toFinset ∈ layer a c (r + l.length) := by
  obtain ⟨hnd, hm⟩ := fresh_list hl
  have := union_layer hX hm fun y hy => hfree y (List.mem_toFinset.mp hy)
  rwa [List.toFinset_card_of_nodup hnd] at this

/-- **`ρ′ = ρ ∪ commitments ∪ fictitious edges` has `α = a + b₀` more edges.** -/
theorem two_lists_layer {r : ℕ} {X : Finset (E a c)} (hX : X ∈ layer a c r)
    {l₁ l₂ : List (E a c)}
    (hl : (l₁ ++ l₂).Pairwise fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2)
    (hfree : ∀ y ∈ l₁ ++ l₂, Free X (.inl y.1) ∧ Free X (.inr y.2)) :
    X ∪ l₁.toFinset ∪ l₂.toFinset ∈ layer a c (r + (l₂.length + l₁.length)) := by
  have := list_layer hX hl hfree
  rwa [List.toFinset_append, ← union_assoc, List.length_append, Nat.add_comm l₁.length] at this

end TheoremP.Mobius.Deferred
