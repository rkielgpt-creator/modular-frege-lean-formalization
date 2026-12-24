module

public import TheoremP.D9EncLayer

@[expose] public section

/-!
# `Fresh` from the tree side (port item 2, `hlayer` (iii))

`hlayer_enc'` (`D9EncLayer`) needs `Fresh (newCommits S y ++ fictEdges Dt y)`: the new
commitments and the fictitious edges have pairwise distinct rows and columns.  `fresh_of_tree`
derives it from three tree-side facts, stated as hypotheses for the third seat:

* (F1) `hord`: `T`'s order has no repeats and lists only edges of `T`, and `T` is a matching;
* (F2) `hnd`: the slot centers followed by the fictitious choices have no repeats
  (`(centers ρ T ++ y.2).Nodup`: distinct centers, distinct choices, no choice is a center);
* (F3) `hcross`: no endpoint of a new commitment (tag-1 edge) is a center or a choice.

Lemmas: `pairEdge_ends` (both endpoints of `pairEdge w x` are `w` or `x`), `fict_ends` (every
endpoint of a fictitious edge is a center or a choice), `fresh_fict` (F2 ⇒ `Fresh` of the
fictitious edges), `fresh_commits` (F1 ⇒ `Fresh` of the new commitments).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Deferred
open Finset Matching

variable {γ W : Type} {a c M N : ℕ}

lemma pairEdge_ends {w x : Vtx a c} {e : E a c} (h : pairEdge w x = some e) :
    (Sum.inl e.1 = w ∨ Sum.inl e.1 = x) ∧ (Sum.inr e.2 = w ∨ Sum.inr e.2 = x) := by
  rcases w with w | w <;> rcases x with x | x <;> simp [pairEdge] at h <;> subst h <;> simp

/-- Every endpoint of a fictitious edge is a center or a choice. -/
lemma fict_ends : ∀ (ws xs : List (Vtx a c)) (f : E a c),
    f ∈ (ws.zip xs).filterMap (fun p => pairEdge p.1 p.2) →
      Sum.inl f.1 ∈ ws ++ xs ∧ Sum.inr f.2 ∈ ws ++ xs
  | [], _, f, hf => by simp at hf
  | _ :: _, [], f, hf => by simp at hf
  | w :: ws, x :: xs, f, hf => by
    rw [List.zip_cons_cons, List.filterMap_cons] at hf
    have key : f ∈ (ws.zip xs).filterMap (fun p => pairEdge p.1 p.2) →
        Sum.inl f.1 ∈ (w :: ws) ++ (x :: xs) ∧ Sum.inr f.2 ∈ (w :: ws) ++ (x :: xs) := by
      intro h
      obtain ⟨h1, h2⟩ := fict_ends ws xs f h
      simp only [List.mem_append, List.mem_cons] at h1 h2 ⊢
      exact ⟨by tauto, by tauto⟩
    cases hp : pairEdge w x with
    | none => rw [hp] at hf; exact key hf
    | some e =>
      rw [hp] at hf
      rcases List.mem_cons.mp hf with rfl | h
      · obtain ⟨h1, h2⟩ := pairEdge_ends hp
        simp only [List.mem_append, List.mem_cons]
        exact ⟨by tauto, by tauto⟩
      · exact key h

/-- (F2) gives `Fresh` of the fictitious edges. -/
lemma fresh_fict : ∀ (ws xs : List (Vtx a c)), (ws ++ xs).Nodup →
    Fresh ((ws.zip xs).filterMap (fun p => pairEdge p.1 p.2))
  | [], _, _ => by simp [Fresh]
  | _ :: _, [], _ => by simp [Fresh]
  | w :: ws, x :: xs, hnd => by
    have hp : (w :: ws ++ x :: xs).Perm (w :: x :: (ws ++ xs)) :=
      List.Perm.cons _ List.perm_middle
    have hnd' := hp.nodup_iff.mp hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨hwx, hw⟩, hx, hrest⟩ := hnd'
    have ih := fresh_fict ws xs hrest
    rw [List.zip_cons_cons, List.filterMap_cons]
    cases hpe : pairEdge w x with
    | none => exact ih
    | some e =>
      unfold Fresh at ih ⊢
      refine List.pairwise_cons.mpr ⟨fun f hf => ?_, ih⟩
      obtain ⟨f1, f2⟩ := fict_ends ws xs f hf
      obtain ⟨e1, e2⟩ := pairEdge_ends hpe
      constructor
      · intro h; rw [h] at e1; rcases e1 with h' | h' <;> rw [h'] at f1 <;> contradiction
      · intro h; rw [h] at e2; rcases e2 with h' | h' <;> rw [h'] at f2 <;> contradiction

/-- (F1) gives `Fresh` of the new commitments. -/
lemma fresh_commits (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c))
    (hT : IsMatching y.1.2) (hnd : (S.order y.1.1 y.1.2).Nodup)
    (hsub : ∀ e ∈ S.order y.1.1 y.1.2, e ∈ y.1.2) :
    Fresh (newCommits S y) := by
  unfold Fresh newCommits
  refine (List.Pairwise.imp_of_mem ?_ hnd).sublist List.filter_sublist
  intro e f he hf hef
  have h := hT e (hsub e he) f (hsub f hf)
  constructor
  · intro h1; exact hef (Prod.ext h1 (h.mp h1))
  · intro h2; exact hef (Prod.ext (h.mpr h2) h2)

/-- **`Fresh` from the tree side**: (F1), (F2), (F3) give the freshness `hlayer_enc'` needs. -/
theorem fresh_of_tree (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (y : Input γ a c (Vtx a c))
    (hT : IsMatching y.1.2) (hord : (S.order y.1.1 y.1.2).Nodup)
    (hsub : ∀ e ∈ S.order y.1.1 y.1.2, e ∈ y.1.2)
    (hnd : (Dt.centers y.1.1 y.1.2 ++ y.2).Nodup)
    (hcross : ∀ e ∈ newCommits S y, Sum.inl e.1 ∉ Dt.centers y.1.1 y.1.2 ++ y.2 ∧
      Sum.inr e.2 ∉ Dt.centers y.1.1 y.1.2 ++ y.2) :
    Fresh (newCommits S y ++ fictEdges Dt y) := by
  unfold Fresh
  refine List.pairwise_append.mpr ⟨fresh_commits S y hT hord hsub,
    fresh_fict _ _ hnd, fun e he f hf => ?_⟩
  obtain ⟨f1, f2⟩ := fict_ends _ _ f hf
  obtain ⟨e1, e2⟩ := hcross e he
  exact ⟨fun h => e1 (h ▸ f1), fun h => e2 (h ▸ f2)⟩

end TheoremP.Mobius.Deferred
