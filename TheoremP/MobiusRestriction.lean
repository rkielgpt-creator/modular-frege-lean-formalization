module

public import TheoremP.MobiusDNF

@[expose] public section
/-! Pulling back restriction coefficients along a complete enumeration of
the surviving rows and columns. -/
noncomputable section
namespace TheoremP.Mobius
open Finset Matching Classical

lemma wt_pullback {α β K : Type} [DecidableEq α] [DecidableEq β] [CommRing K]
    (e : α ↪ β) (F : Finset β) (f : Finset β → K) (T : Finset α) :
    wt (fun U => f (F ∪ U.map e)) T = Switch.coeff f F (T.map e) := by
  unfold wt Switch.coeff
  refine sum_bij (fun U _ => U.map e) ?_ ?_ ?_ ?_
  · intro U hu
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · intro U _ V _ he
    exact (mapEmbedding e).injective he
  · intro U hu
    obtain ⟨V,hv,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hu)
    exact ⟨V,mem_powerset.mpr hv,rfl⟩
  · intro U _
    simp

variable {m n a b p k D : ℕ}

/-- A matching on the old board and exact enumerations of all free vertices. -/
structure Restriction (a b m n : ℕ) where
  fixed : Finset (E a b)
  valid : IsMatching fixed
  row : Fin m ↪ Fin a
  col : Fin n ↪ Fin b
  row_free : ∀ i, Free fixed (.inl (row i))
  col_free : ∀ j, Free fixed (.inr (col j))
  rows : ∀ i, Free fixed (.inl i) → ∃ i', row i' = i
  cols : ∀ j, Free fixed (.inr j) → ∃ j', col j' = j

namespace Restriction
variable (r : Restriction a b m n)

def edge := r.row.prodMap r.col
def vertex := r.row.sumMap r.col
def extend (M : Finset (E m n)) := r.fixed ∪ M.map r.edge
def pull (f : Fn p a b) : Fn p m n := fun M => f (r.extend M)

def residual (J : Finset (E a b)) := J.preimage r.edge r.edge.injective.injOn
def heavy (H : Finset (Vtx a b)) := H.preimage r.vertex r.vertex.injective.injOn

lemma heavy_le (H : Finset (Vtx a b)) : (r.heavy H).card ≤ H.card := by
  rw [heavy,card_preimage]
  exact card_filter_le _ _

lemma free (w : Vtx m n) : Free r.fixed (r.vertex w) := by
  cases w with
  | inl i => exact r.row_free i
  | inr j => exact r.col_free j

lemma covers {w : Vtx a b} (h : Free r.fixed w) : ∃ w', r.vertex w' = w := by
  cases w with
  | inl i =>
    obtain ⟨j,rfl⟩ := r.rows i h
    exact ⟨.inl j,rfl⟩
  | inr i =>
    obtain ⟨j,rfl⟩ := r.cols i h
    exact ⟨.inr j,rfl⟩

lemma incident (e : E m n) (w : Vtx m n) :
    At (r.vertex w) (r.edge e) ↔ At w e := by
  cases w with
  | inl i => exact r.row.injective.eq_iff
  | inr j => exact r.col.injective.eq_iff

lemma separate {e : E a b} (he : e ∈ r.fixed) (f : E m n) :
    e.1 ≠ (r.edge f).1 ∧ e.2 ≠ (r.edge f).2 :=
  ⟨r.row_free f.1 e he,r.col_free f.2 e he⟩

lemma disjoint (M : Finset (E m n)) : Disjoint r.fixed (M.map r.edge) := by
  apply disjoint_left.mpr
  intro e he h
  obtain ⟨f,_,rfl⟩ := mem_map.mp h
  exact (r.separate he f).1 rfl

lemma matching {M : Finset (E m n)} (hm : IsMatching M) : IsMatching (r.extend M) := by
  intro e he f hf
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
  · exact r.valid _ he _ hf
  · obtain ⟨f,_,rfl⟩ := mem_map.mp hf
    exact iff_of_false (r.separate he f).1 (r.separate he f).2
  · obtain ⟨e,_,rfl⟩ := mem_map.mp he
    exact iff_of_false (r.separate hf e).1.symm (r.separate hf e).2.symm
  · obtain ⟨e,heM,rfl⟩ := mem_map.mp he
    obtain ⟨f,hfM,rfl⟩ := mem_map.mp hf
    exact r.row.injective.eq_iff.trans ((hm _ heM _ hfM).trans r.col.injective.eq_iff.symm)

lemma avoid (M : Finset (E m n)) (J : Finset (E a b)) :
    Disjoint (r.extend M) J ↔ Disjoint r.fixed J ∧ Disjoint M (r.residual J) := by
  rw [extend,disjoint_union_left]
  apply and_congr_right
  intro _
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h e he hj
    exact h (mem_map.mpr ⟨_,he,rfl⟩) (mem_preimage.mp hj)
  · intro h e he hj
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact h hf (mem_preimage.mpr hj)

lemma hit_iff (M : Finset (E m n)) (H : Finset (Vtx a b)) :
    Hits (r.extend M) H ↔ Hits M (r.heavy H) := by
  constructor
  · intro h w hw
    obtain ⟨e,he,hat⟩ := h (r.vertex w) (mem_preimage.mp hw)
    rcases mem_union.mp he with h1|h2
    · exact False.elim (r.free w e h1 hat)
    · obtain ⟨e,heM,rfl⟩ := mem_map.mp h2
      exact ⟨e,heM,(r.incident e w).mp hat⟩
  · intro h w hw
    by_cases hf : Free r.fixed w
    · obtain ⟨w,rfl⟩ := r.covers hf
      obtain ⟨e,he,hat⟩ := h w (mem_preimage.mpr hw)
      exact ⟨r.edge e, mem_union_right _ (mem_map.mpr ⟨_,he,rfl⟩),(r.incident e w).mpr hat⟩
    · unfold Free at hf
      push Not at hf
      obtain ⟨e,he,hat⟩ := hf
      exact ⟨e,mem_union_left _ he,hat⟩

lemma allowed_pull (p : ℕ) (H : Finset (Vtx a b)) (J : Finset (E a b)) :
    r.pull (allowed p H J) =
      if Disjoint r.fixed J then allowed p (r.heavy H) (r.residual J) else 0 := by
  ext M
  by_cases h : Disjoint r.fixed J <;> simp [pull,allowed,r.avoid,r.hit_iff,h]

lemma coeff_pull (f : Fn p a b) (T : Finset (E m n)) :
    wt (r.pull f) T = Switch.coeff f r.fixed (T.map r.edge) :=
  wt_pullback r.edge r.fixed f T

end Restriction
end TheoremP.Mobius
