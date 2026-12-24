module

public import TheoremP.Matching

@[expose] public section

/-!
# Reading marked and unmarked centers in a simultaneous block

Private proof-complexity project, H10. The D9 block layout and words record
selected classes and the unmarked centers in each selected class. At replay
time the true free set is hidden. The reader uses populations on the original
board, together with the oriented pending marks. It does not use that free set.

The proof covers both completed blocks and a last interrupted block with
no later centers. In the latter case no coverage of the unqueried vertices
of selected classes is assumed.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching

variable {m n B : ℕ}

/-- All original vertices in the recorded classes, including covered ones. -/
def selectedPopulation (pop : Fin B → Finset (Vtx m n)) (sel : Finset (Fin B)) :
    Finset (Vtx m n) := sel.biUnion pop

/-- The decoder knows the pending marked centers, the original populations,
and the selection and subsets read from the block code. -/
def readCenters (pop : Fin B → Finset (Vtx m n)) (pending : Finset (Vtx m n))
    (data : Finset (Fin B) × (Fin B → Finset (Vtx m n))) : Finset (Vtx m n) :=
  (pending ∩ selectedPopulation pop data.1) ∪ data.1.biUnion data.2

/-- At a completed block all selected free vertices have an actual answer.
At an interrupted last block all pending marks belong to the current block.
In either case the decoder can decide membership in the current block for
every pending mark without knowing the actual free set. -/
theorem pending_inter_eq
    {T now : Finset (E m n)} {current pending free sel : Finset (Vtx m n)}
    (hT : IsMatching T) (hnow : now ⊆ T)
    (hcur : current ⊆ sel)
    (hlater : ∀ x ∈ pending \ current, x ∈ free ∧ ∃ e ∈ T \ now, At x e)
    (hcomplete : (∀ x ∈ free ∩ sel, ∃ e ∈ now, At x e) ∨ pending ⊆ current) :
    pending ∩ sel = pending ∩ current := by
  refine Subset.antisymm (fun x hx => ?_) (inter_subset_inter_left hcur)
  obtain ⟨hp, hs⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨hp, ?_⟩
  rcases hcomplete with hc | hc
  · by_contra hmiss
    obtain ⟨hf, e, he, heAt⟩ := hlater x (mem_sdiff.mpr ⟨hp, hmiss⟩)
    obtain ⟨g, hg, hgAt⟩ := hc x (mem_inter.mpr ⟨hf, hs⟩)
    obtain ⟨het, hen⟩ := mem_sdiff.mp he
    exact not_matching_of_at het (hnow hg) heAt hgAt (fun eq => hen (eq ▸ hg)) hT
  · exact hc hp

/-- Full center recovery, using the exact pair shape of D9BlockEnc.centerField.
The unmarked subsets have no entries outside the selected classes. -/
theorem readCenters_correct
    (pop : Fin B → Finset (Vtx m n)) (sel : Finset (Fin B))
    {T now : Finset (E m n)} {current pending free : Finset (Vtx m n)}
    (hT : IsMatching T) (hnow : now ⊆ T)
    (hcur : current ⊆ selectedPopulation pop sel)
    (hlater : ∀ x ∈ pending \ current, x ∈ free ∧ ∃ e ∈ T \ now, At x e)
    (hcomplete : (∀ x ∈ free ∩ selectedPopulation pop sel, ∃ e ∈ now, At x e)
      ∨ pending ⊆ current) :
    readCenters pop pending
      (sel, fun i => if i ∈ sel then (current \ pending) ∩ pop i else ∅) = current := by
  have hp := pending_inter_eq hT hnow hcur hlater hcomplete
  change (pending ∩ selectedPopulation pop sel) ∪
    sel.biUnion (fun i => if i ∈ sel then (current \ pending) ∩ pop i else ∅) = current
  rw [hp]
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h
    · exact (mem_inter.mp h).2
    · obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
      rw [ite_eq_left hi] at h
      exact (mem_sdiff.mp (mem_inter.mp h).1).1
  · intro hx
    by_cases h : x ∈ pending
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
    · obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp (hcur hx)
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, hi, ?_⟩)
      rw [ite_eq_left hi]
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,hx'⟩

end TheoremP.Mobius.Deferred
