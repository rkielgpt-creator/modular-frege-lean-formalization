module

public import TheoremP.D9Enc
public import TheoremP.D9RestrictLayer
public import TheoremP.D9Words

@[expose] public section

/-!
# `hlayer` (ii) and (iii) on the second seat's encoder (port item 2)

For `Dt = EncData.ofRestriction centers word` (`D9Enc`) and a pair `y` with restriction
`r = y.1.1` (`r.fixed` of size `m − n`):

* (iii) `rhoPrime_layer`: if the new commitments followed by the fictitious edges have pairwise
  distinct rows and columns (freshness: D1's tree part and `cstate_fresh`, third seat), then
  `ρ′ = r.fixed ∪ newCommits.map r.edge ∪ fictEdges.map r.edge` lies in
  `layer (m+b) m (m − n + (|fictEdges| + |newCommits|))`;
* `hlayer_enc`: clauses (ii) and (iii) of `hlayer` in `DecoderCode`'s form, from that
  freshness and the two counting properties of `word` (a parameter of `D9Enc`):
  `|fictEdges| = wordA (word y)` = the slot count, and `|fictEdges| + |newCommits| = wordα`.
  (Choices confirmed: tag 1 = new commitments, the only `T`-edges entering `ρ′`; a star
  answer carries tag 0 and enters `ρ′` through its fictitious partner.)

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Switch.DNF

variable {m n b : ℕ} {W : Type}

/-- Pairwise distinct rows and columns. -/
def Fresh {a c : ℕ} (l : List (E a c)) : Prop := l.Pairwise fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2

lemma fresh_map (r : Restriction (m+b) m (n+b) n) {l : List (E (n+b) n)} (h : Fresh l) :
    Fresh (l.map r.edge) := by
  unfold Fresh at h ⊢
  rw [List.pairwise_map]
  refine h.imp fun {e f} hef => ⟨?_, ?_⟩
  · simp only [Restriction.edge, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
      Prod.map_fst]
    exact fun h' => hef.1 (r.row.injective h')
  · simp only [Restriction.edge, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
      Prod.map_snd]
    exact fun h' => hef.2 (r.col.injective h')

/-- **`hlayer` (iii)** for the encoder with the restriction maps. -/
theorem rhoPrime_layer
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hfix : y.1.1.fixed ∈ layer (m+b) m (m-n))
    (hfresh : Fresh (newCommits S y ++ fictEdges (EncData.ofRestriction centers word) y)) :
    rhoPrime (EncData.ofRestriction centers word) S y ∈ layer (m+b) m
      (m - n + ((fictEdges (EncData.ofRestriction centers word) y).length +
        (newCommits S y).length)) := by
  have hf := fresh_map y.1.1 hfresh
  rw [List.map_append] at hf
  have h := two_lists_layer hfix hf fun e he => by
    rw [List.mem_append, List.mem_map, List.mem_map] at he
    rcases he with ⟨e', _, rfl⟩ | ⟨e', _, rfl⟩ <;>
      exact ⟨y.1.1.row_free e'.1, y.1.1.col_free e'.2⟩
  simp only [List.length_map] at h
  exact h

/-- **`hlayer` (ii) and (iii)** in `DecoderCode`'s form. -/
theorem hlayer_enc {j N₂ L : ℕ}
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Word j N₂ L)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (slots : ℕ)
    (hfix : y.1.1.fixed ∈ layer (m+b) m (m-n))
    (hfresh : Fresh (newCommits S y ++ fictEdges (EncData.ofRestriction centers word) y))
    (hA : slots = wordA (word y))
    (hα : (fictEdges (EncData.ofRestriction centers word) y).length +
      (newCommits S y).length = wordα (word y)) :
    slots = wordA (enc (EncData.ofRestriction centers word) S y).2 ∧
      (enc (EncData.ofRestriction centers word) S y).1 ∈
        layer (m+b) m (m - n + wordα (enc (EncData.ofRestriction centers word) S y).2) := by
  refine ⟨hA, ?_⟩
  have := rhoPrime_layer centers word S y hfix hfresh
  rw [hα] at this
  exact this

/-- `hlayer_enc` with `hfix` discharged (`fixed_layer`). -/
theorem hlayer_enc' {j N₂ L : ℕ}
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Word j N₂ L)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (slots : ℕ)
    (hfresh : Fresh (newCommits S y ++ fictEdges (EncData.ofRestriction centers word) y))
    (hA : slots = wordA (word y))
    (hα : (fictEdges (EncData.ofRestriction centers word) y).length +
      (newCommits S y).length = wordα (word y)) :
    slots = wordA (enc (EncData.ofRestriction centers word) S y).2 ∧
      (enc (EncData.ofRestriction centers word) S y).1 ∈
        layer (m+b) m (m - n + wordα (enc (EncData.ofRestriction centers word) S y).2) :=
  hlayer_enc centers word S y slots (fixed_layer y.1.1) hfresh hA hα

end TheoremP.Mobius.Deferred
