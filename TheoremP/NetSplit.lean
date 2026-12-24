module

public import TheoremP.NetPHP

@[expose] public section
/-! Pair the matched vertices in each copy as additional reserve indices. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common
variable {a c m l n b k r s : ℕ}

def together (τ : Restriction a c m l) (ρ : Restriction m l (n+b) n) :
    Restriction a c (n+b) n where
  fixed := τ.extend ρ.fixed
  valid := τ.matching ρ.valid
  row := ρ.row.trans τ.row
  col := ρ.col.trans τ.col
  row_free := by
    intro i e he
    rcases mem_union.mp he with h|h
    · exact τ.row_free _ e h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact fun eq => ρ.row_free i f hf (τ.row.injective eq)
  col_free := by
    intro j e he
    rcases mem_union.mp he with h|h
    · exact τ.col_free _ e h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact fun eq => ρ.col_free j f hf (τ.col.injective eq)
  rows := by
    intro i hi
    obtain ⟨i,rfl⟩ := τ.rows i fun e he => hi e (mem_union_left _ he)
    obtain ⟨j,hj⟩ := ρ.rows i fun e he eq =>
      hi (τ.edge e) (mem_union_right _ (mem_map.mpr ⟨_,he,rfl⟩)) (congrArg τ.row eq)
    exact ⟨j,congrArg τ.row hj⟩
  cols := by
    intro i hi
    obtain ⟨i,rfl⟩ := τ.cols i fun e he => hi e (mem_union_left _ he)
    obtain ⟨j,hj⟩ := ρ.cols i fun e he eq =>
      hi (τ.edge e) (mem_union_right _ (mem_map.mpr ⟨_,he,rfl⟩)) (congrArg τ.col eq)
    exact ⟨j,congrArg τ.col hj⟩

lemma together_residual (τ : Restriction a c m l) (ρ : Restriction m l (n+b) n)
    (F : Finset (E a c)) :
    ρ.residual (τ.residual F) = (together τ ρ).residual F := by
  ext
  simp only [Restriction.residual,mem_preimage]
  rfl

variable (R : Restriction (a+b) a (n+b) n)
def splitRow : (Fin (n+b) ⊕ ↥R.fixed) ≃ Fin (a+b) :=
  Equiv.ofBijective (Sum.elim R.row (fun e : ↥R.fixed => e.val.1)) (by
    constructor
    · rintro (i|e) (j|f) h
      · exact congrArg Sum.inl (R.row.injective h)
      · exact (R.row_free i _ f.property h.symm).elim
      · exact (R.row_free j _ e.property h).elim
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext h
          ((R.valid _ e.property _ f.property).mp h)))
    · intro i
      by_cases hi : Free R.fixed (.inl i)
      · obtain ⟨j,rfl⟩ := R.rows i hi
        exact ⟨.inl j,rfl⟩
      unfold Free at hi
      push Not at hi
      obtain ⟨e,he,h⟩ := hi
      exact ⟨.inr ⟨e,he⟩,h⟩)

def splitCol : (Fin n ⊕ ↥R.fixed) ≃ Fin a :=
  Equiv.ofBijective (Sum.elim R.col (fun e : ↥R.fixed => e.val.2)) (by
    constructor
    · rintro (i|e) (j|f) h
      · exact congrArg Sum.inl (R.col.injective h)
      · exact (R.col_free i _ f.property h.symm).elim
      · exact (R.col_free j _ e.property h).elim
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext
          ((R.valid _ e.property _ f.property).mpr h) h))
    · intro i
      by_cases hi : Free R.fixed (.inr i)
      · obtain ⟨j,rfl⟩ := R.cols i hi
        exact ⟨.inl j,rfl⟩
      unfold Free at hi
      push Not at hi
      obtain ⟨e,he,h⟩ := hi
      exact ⟨.inr ⟨e,he⟩,h⟩)

abbrev Extra (k r : ℕ) := (Fin k × ↥R.fixed) ⊕ Fin r

def retile {u v : ℕ} (e : (Fin v ⊕ ↥R.fixed) ≃ Fin u) :
    TileIndex k u r ≃ TileIndex k v (Fintype.card (Extra R k r)) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) e.symm).trans
      (Equiv.prodSumDistrib _ _ _)) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)))

lemma retile_free {u v : ℕ} (e : (Fin v ⊕ ↥R.fixed) ≃ Fin u) (j : Fin k) (i : Fin v) :
    retile (r:=r) R e (.inl (j,e (.inl i))) = .inl (j,i) := by
  simp [retile,Equiv.prodSumDistrib,Equiv.sumAssoc]

lemma retile_fixed {u v : ℕ} (e : (Fin v ⊕ ↥R.fixed) ≃ Fin u) (j : Fin k) (i : ↥R.fixed) :
    retile (r:=r) R e (.inl (j,e (.inr i))) =
    .inr (Fintype.equivFin (Extra R k r) (.inl (j,i))) := by
  simp [retile,Equiv.prodSumDistrib,Equiv.sumAssoc]

lemma retile_old {u v : ℕ} (e : (Fin v ⊕ ↥R.fixed) ≃ Fin u) (j : Fin r) :
    retile (k:=k) R e (.inr j) = .inr (Fintype.equivFin (Extra R k r) (.inr j)) := rfl

end TheoremP.Mobius.NetData
