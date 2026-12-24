module

public import TheoremP.D9Fresh

@[expose] public section

/-!
# The tag-0 convention (port item 2, `counting_spec`), and `hlayer` (ii)–(iii) from the tree

`counting_spec` (`D9Enc`) needs `slots = #tag-0 edges` and `|fictEdges| = #tag-0 edges`.
`tagZero_spec` derives both from the tag-0 convention, stated as hypotheses for the third seat:

* (Z1) `hcent`: one center per tag-0 edge (`|centers ρ T| = #tag 0`, as `centersAux` gives);
* (Z2) `hslots`: one slot per tag-0 edge (`slots = #tag 0`);
* (Z3) `hside`: each center is paired with a choice on the other side (`pairEdge` is defined);

plus the choices being a transcript of length `slots` (`transcripts_length`, no hypothesis).

`hlayer_tree` then gives clauses (ii) and (iii) of `hlayer` for `enc` with
`word = mkWord S Wp`, from (F1)–(F3) of `D9Fresh` and (Z1)–(Z3).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
namespace TheoremP.Mobius.Deferred
open Finset Matching

variable {γ W : Type} {a c M N : ℕ}

/-- When every pair is defined, there is one fictitious edge per pair. -/
lemma filterMap_pairEdge_length : ∀ (l : List (Vtx a c × Vtx a c)),
    (∀ p ∈ l, (pairEdge p.1 p.2).isSome) →
    (l.filterMap (fun p => pairEdge p.1 p.2)).length = l.length
  | [], _ => rfl
  | p :: l, h => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h p List.mem_cons_self)
    rw [List.filterMap_cons, he, List.length_cons, List.length_cons,
      filterMap_pairEdge_length l fun q hq => h q (List.mem_cons_of_mem _ hq)]

lemma fictEdges_length (ws xs : List (Vtx a c))
    (h : ∀ p ∈ ws.zip xs, (pairEdge p.1 p.2).isSome) :
    ((ws.zip xs).filterMap (fun p => pairEdge p.1 p.2)).length = (ws.zip xs).length :=
  filterMap_pairEdge_length _ h

/-- **The tag-0 convention gives `counting_spec`'s hypotheses.** -/
theorem tagZero_spec {σ : Type} (opts : σ → Finset (Vtx a c)) (next : σ → Vtx a c → σ) (s : σ)
    (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c))
    (slots : ℕ) (hy : y.2 ∈ transcripts opts next slots s)
    (hcent : (Dt.centers y.1.1 y.1.2).length = (withTag S y 0).length)
    (hslots : slots = (withTag S y 0).length)
    (hside : ∀ p ∈ (Dt.centers y.1.1 y.1.2).zip y.2, (pairEdge p.1 p.2).isSome) :
    (fictEdges Dt y).length = (withTag S y 0).length := by
  unfold fictEdges
  rw [fictEdges_length _ _ hside, List.length_zip, hcent,
    transcripts_length opts next slots s y.2 hy, hslots, min_self]

end TheoremP.Mobius.Deferred

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Switch.DNF

variable {m n b : ℕ}

/-- **`hlayer` (ii) and (iii) from the tree side**, for `enc` with `word = mkWord S Wp`:
freshness (F1)–(F3) and the tag-0 convention (Z1)–(Z3). -/
theorem hlayer_tree {j N₂ L : ℕ} {σ : Type} (opts : σ → Finset (Vtx (n+b) n))
    (next : σ → Vtx (n+b) n → σ) (s : σ)
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (Wp : WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (slots : ℕ)
    (hj : (S.order y.1.1 y.1.2).length = j)
    (hy : y.2 ∈ transcripts opts next slots s)
    -- (F1)–(F3)
    (hT : IsMatching y.1.2) (hord : (S.order y.1.1 y.1.2).Nodup)
    (hsub : ∀ e ∈ S.order y.1.1 y.1.2, e ∈ y.1.2)
    (hnd : (centers y.1.1 y.1.2 ++ y.2).Nodup)
    (hcross : ∀ e ∈ newCommits S y, Sum.inl e.1 ∉ centers y.1.1 y.1.2 ++ y.2 ∧
      Sum.inr e.2 ∉ centers y.1.1 y.1.2 ++ y.2)
    -- (Z1)–(Z3)
    (hcent : (centers y.1.1 y.1.2).length = (withTag S y 0).length)
    (hslots : slots = (withTag S y 0).length)
    (hside : ∀ p ∈ (centers y.1.1 y.1.2).zip y.2, (pairEdge p.1 p.2).isSome) :
    slots = wordA (enc (EncData.ofRestriction centers (mkWord S Wp)) S y).2 ∧
      (enc (EncData.ofRestriction centers (mkWord S Wp)) S y).1 ∈ layer (m+b) m
        (m - n + wordα (enc (EncData.ofRestriction centers (mkWord S Wp)) S y).2) := by
  set Dt := EncData.ofRestriction centers (mkWord S Wp)
  have hf := tagZero_spec opts next s Dt S y slots hy hcent hslots hside
  obtain ⟨hA, hα⟩ := counting_spec Dt S Wp y hj slots hslots hf
  exact hlayer_enc' centers (mkWord S Wp) S y slots
    (fresh_of_tree Dt S y hT hord hsub hnd hcross) hA hα

end TheoremP.Mobius.Deferred
