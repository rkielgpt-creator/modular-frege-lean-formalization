module

public import TheoremP.D9SourceTracePending
public import TheoremP.D9DecodeStage

@[expose] public section

/-!
# Why future marks cannot change the current class block

A notice can point only at a center of its own or some later frame.
This remains true when there are any number of empty intervening blocks.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame.Source
open Finset Classical Matching Deferred

variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t

theorem disclosed_by {α : Type} (pre fs : List Frm) (f : Frm)
    (ho : Ordered (pre ++ f::fs)) (I : Finset α)
    (stage : α → ℕ) (notice : α → Finset Orig)
    (htime : ∀ i ∈ I, notice i ⊆ (collect ((pre ++ f::fs).drop (stage i))).toFinset) :
    let marked := I.biUnion notice
    let disclosed := (I.filter fun i => stage i ≤ pre.length).biUnion notice
    marked ⊆ (collect (pre ++ f::fs)).toFinset ∧
    disclosed ⊆ marked ∧ marked ∩ f.cs.toFinset ⊆ disclosed := by
  intro marked disclosed
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hx
    obtain ⟨g,hg,hxg⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (htime i hi hn))
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g,List.mem_of_mem_drop hg,hxg⟩)
  · intro x hx
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hn⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hm
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,hn⟩
    by_contra! h
    obtain ⟨g,hg,hxg⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (htime i hi hn))
    have hg' : g ∈ (pre ++ f::fs).drop (pre.length + 1) :=
      List.drop_subset_drop_left _ h hg
    rw [← List.drop_drop,List.drop_left] at hg'
    have hx' : x ∈ collect fs := List.mem_flatMap.mpr ⟨g,hg',hxg⟩
    exact (ordered_suffix pre (f::fs) ho).2.1 x hx' (f.selected hf)

local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n

/-- Each fictitious edge carries an oriented center in the precise
suffix required by disclosed_by. There is no requirement that earlier
and later stages disclose disjoint sets of marks. -/
theorem marked_position (ρ : Rs) (cs l : List Loc) (xs : List Frm) (u : ℕ)
    (hc : cs.map ρ.vertex = collect xs)
    {e : E (n+b) n} (he : e ∈ fictSet cs l (collect (xs.take u)).length) :
    ∃ (i : ℕ) (hi : i < cs.length) (hl : i < l.length),
      (collect (xs.take u)).length ≤ i ∧ pairEdge cs[i] l[i] = some e ∧
        ρ.vertex cs[i] ∈ (collect (xs.drop u)).toFinset := by
  obtain ⟨i,hl,hi,hu,heq⟩ := (mem_filter.mp he).2
  refine ⟨i,hi,hl,hu,heq,List.mem_toFinset.mpr ?_⟩
  have hc' : cs.map ρ.vertex = collect (xs.take u) ++ collect (xs.drop u) := by
    rw [hc]
    unfold collect
    rw [← List.flatMap_append,List.take_append_drop]
  have hd : cs[i] ∈ cs.drop (collect (xs.take u)).length := by
    refine List.mem_drop_iff_getElem.mpr ⟨i - (collect (xs.take u)).length,by omega,?_⟩
    simp only [Nat.add_sub_of_le hu]
  have hm := List.mem_map_of_mem (f := ρ.vertex) hd
  rwa [List.map_drop,hc',List.drop_left] at hm

end TheoremP.Mobius.Stage.ClassFrame.Source
