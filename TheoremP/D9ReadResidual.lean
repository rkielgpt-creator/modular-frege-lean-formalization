module

public import TheoremP.D9MaskQuery
public import TheoremP.D9StarSegment
public import TheoremP.D9Partners
public import TheoremP.D9WordIdx
public import TheoremP.D9Lift

@[expose] public section

/-!
# Reading a residual answer on the decoder's board

A completed class block gives a bound on the *local* remainder.
It also bounds the length of the list on the *original* board seen by
the decoder, even in the presence of future insertions. Thus one
n/4096 field recovers a present or Q edge whenever it is disjoint from
those insertions. No ordering of the restriction's row/column labels is
used in the index. The field indexes a list computed on the full board.

Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
variable {m n b : ℕ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Full" => E (m+b) m
local notation "Ed" => E (n+b) n

/-- Counting on the free part after lifting a prefix to the original board. -/
theorem freeList_lift (ρ : Rs) (C : Finset Full) (P : Finset Ed) :
    freeList C (ρ.extend P) = ((ρ.residual C).filter (freeE P)).map ρ.edge := by
  ext e
  simp only [freeList, mem_filter, mem_map, mem_residual, freeE]
  constructor
  · rintro ⟨he, hr, hc⟩
    have hsub : ρ.fixed ⊆ ρ.extend P := subset_union_left
    obtain ⟨x,hx⟩ := ρ.rows e.1 (Deferred.free_mono hsub hr)
    obtain ⟨y,hy⟩ := ρ.cols e.2 (Deferred.free_mono hsub hc)
    have heq : ρ.edge (x,y) = e := Prod.ext hx hy
    refine ⟨(x,y), ⟨(show ρ.edge (x,y) ∈ C by rw [heq]; exact he), ?_, ?_⟩, heq⟩
    · apply (ρ.free_extend P (.inl x)).mp
      change Free _ (.inl (ρ.row x))
      rwa [hx]
    · apply (ρ.free_extend P (.inr y)).mp
      change Free _ (.inr (ρ.col y))
      rwa [hy]
  · rintro ⟨f, ⟨he, hr, hc⟩, rfl⟩
    exact ⟨he, (ρ.free_extend P (.inl f.1)).mpr hr, (ρ.free_extend P (.inr f.2)).mpr hc⟩

variable {fam : List (Term (n+b) n)}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {A : ℕ} {J : Term (n+b) n} {C R : Finset (E (m+b) m)} {ρ : (Restriction (m+b) m (n+b) n)}
    {st y : State (n+b) n} {l : List (Step (n+b) n)}

theorem resCands_after_class (h : ClassRemainder fam A query) (hJ : J ∈ fam)
    (hC : J.C = ρ.residual C)
    (hs : StarSegment (query st J) st y l) (hc : ∀ w ∈ query st J, ¬ FreeV y.P w)
    (ha : ρ.extend y.P ⊆ R) :
    (resCands R C).length ≤ A := by
  change (freeList C R).toList.length ≤ A
  rw [Finset.length_toList]
  apply (residual_card_le ha).trans
  rw [freeList_lift, card_map, ← hC]
  refine (card_le_card ?_).trans (h st J hJ)
  intro e he
  obtain ⟨he,hf⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, freeE_mono hs.mono hf, fun hw => hc _ hw hf.1, fun hw => hc _ hw hf.2⟩

/-- An uninserted residual edge can be read from the augmented board.
The hypotheses may use a singleton for W or all the remaining edges
currently disjoint from that board. -/
theorem resField_after_class [NeZero A] (h : ClassRemainder fam A query) (hJ : J ∈ fam)
    (hC : J.C = ρ.residual C)
    (hs : StarSegment (query st J) st y l) (hc : ∀ w ∈ query st J, ¬ FreeV y.P w)
    (ha : ρ.extend y.P ⊆ R)
    {W : Finset Full} (hm : IsMatching (R ∪ W)) (hd : Disjoint R W)
    {e : Ed} (he : e ∈ J.C) (hw : ρ.edge e ∈ W) :
    resField.read R C (resField.idx A R C (ρ.edge e)) = some (ρ.edge e) := by
  rw [hC, mem_residual] at he
  have hmem := residual_mem hm hd he hw
  apply IdxField.read_idx
  · exact mem_toList.mpr hmem
  · exact resCands_after_class h hJ hC hs hc ha

end TheoremP.Mobius.Stage
