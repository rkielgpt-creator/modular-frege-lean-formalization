module

public import FregeAppendixCGeometry

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light ModTree
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000
variable {M n b w L k p : ℕ}

theorem appendixForbiddenCard (T : OriginalTerm M b w) :
    (appendixForbidden T).card=w*M := by
  let A := T.1.1.sigma (fun i => (univ : Finset (Fin (2*M)))\(T.2 i).1)
  let e : (Σ _i:Fin (2*M+b),Fin (2*M)) ↪ E (2*M+b) (2*M) :=
    ⟨fun z=>(z.1,z.2),by intro x y h; cases x; cases y; cases h; rfl⟩
  have he : A.map e=appendixForbidden T := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,hzx⟩ := mem_map.mp hx
      rcases z with ⟨i,j⟩
      change (i,j)=x at hzx
      subst x
      have hz' := mem_sigma.mp hz
      exact mem_filter.mpr ⟨mem_univ _,hz'.1,(mem_sdiff.mp hz'.2).2⟩
    · intro hx
      have hx' := mem_filter.mp hx
      refine mem_map.mpr ⟨⟨x.1,x.2⟩,?_,rfl⟩
      exact mem_sigma.mpr ⟨hx'.2.1,mem_sdiff.mpr ⟨mem_univ _,hx'.2.2⟩⟩
  have hcard : ∀ i:Fin (2*M+b), ((univ : Finset (Fin (2*M)))\(T.2 i).1).card=M := by
    intro i
    rw [card_sdiff_of_subset (subset_univ _),(T.2 i).2,card_univ,Fintype.card_fin]
    omega
  rw [←he,card_map,card_sigma]
  simp [hcard,T.1.2]

def appendixTreeTerm (p:ℕ) (T:OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .neg (.dis ((appendixForbidden T).toList.map Tree.var))

theorem appendixTreeTermSize (p:ℕ) (T:OriginalTerm M b w) :
    (appendixTreeTerm p T).size=w*M+2 := by
  simp [appendixTreeTerm,Tree.size,List.map_map,Function.comp_def,appendixForbiddenCard] <;> ring

def appendixTreeList (p:ℕ) (a:Fin L→OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .dis (List.ofFn fun i=>appendixTreeTerm p (a i))

theorem appendixTreeListSize (p:ℕ) (a:Fin L→OriginalTerm M b w) :
    (appendixTreeList p a).size=L*(w*M+2)+1 := by
  simp [appendixTreeList,Tree.size,List.map_ofFn,Function.comp_def,appendixTreeTermSize,List.ofFn_const,List.sum_replicate_nat] <;> ring

theorem appendixTreeCollectionSize (p L₀:ℕ) (fam:Fin L₀→Fin L→OriginalTerm M b w) :
    ModTree.size (List.ofFn fun i=>appendixTreeList p (fam i))=L₀*(L*(w*M+2)+1) := by
  unfold ModTree.size
  simp [List.map_ofFn,Function.comp_def,appendixTreeListSize,List.ofFn_const,List.sum_replicate_nat] <;> ring


#print axioms appendixForbiddenCard
#print axioms appendixTreeCollectionSize
end TheoremP.Mobius.Stage
