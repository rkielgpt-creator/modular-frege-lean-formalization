module

public import TheoremP.NetSplit

@[expose] public section
/-! Signed action for a full, fixed or partially deleted original row. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical MvPolynomial ModFrege Graded Matching Common
variable {p a m n b : ℕ} [Fact p.Prime] {σ : Type}
  {τ : Last a m b} {ρ : Last m n b}
  {S : System p σ (Space p n b)} {x : E (n+b) n → σ} {z : Poly p σ}

def pairMark (e : E (a+b) a) (q : Bool) : Mark (a+b) a :=
  some (if q then edgesAt (.inl e.1) \ {e} else {e})

lemma constant_read (c q : Bool) (he : S.ev z = if c then 1 else 0) :
    Reads τ ρ S x (flip q z) (fixed (if c then !q else q)) := by
  cases c <;> cases q <;> simp [Reads,Survives,fixed,flip,he,residual_empty,Literal.zero]

lemma fixed_row (R : Last a n b) (e : E (a+b) a) (w : ↥R.fixed)
    (hw : e.1 = w.val.1) (q : Bool)
    (he : S.ev z = if e.2 = w.val.2 then 1 else 0)
    (hr : R = together τ ρ) : Reads τ ρ S x (flip q z) (pairMark e q) := by
  have hu (u : E (a+b) a) (h : u ∈ R.fixed) (hu : u.1 = e.1) : u = w :=
    Prod.ext (hu.trans hw) ((R.valid _ h _ w.property).mp (hu.trans hw))
  have hp (u : E (n+b) n) : (R.edge u).1 ≠ e.1 :=
    fun h => (R.separate w.property u).1 (h.trans hw).symm
  have hs (F : Finset (E (a+b) a)) (hF : ∀ u ∈ F, u.1 = e.1) : R.residual F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun u h => hp u (hF _ (mem_preimage.mp h))
  have hd : Disjoint R.fixed {e} ↔ e.2 ≠ w.val.2 := by
    rw [disjoint_singleton_right]
    exact ⟨fun hh heq => hh ((Prod.ext hw heq : e = w.val).symm ▸ w.property),
      fun h he => h (congrArg Prod.snd (hu _ he rfl))⟩
  have hn : Disjoint R.fixed (edgesAt (.inl e.1) \ {e}) ↔ e.2 = w.val.2 := by
    constructor
    · intro h
      by_contra hne
      exact disjoint_left.mp h w.property (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hw.symm⟩,fun h' => hne
          (congrArg Prod.snd (mem_singleton.mp h').symm)⟩)
    · intro h
      apply disjoint_left.mpr
      intro u hU hs
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
      exact h2 (mem_singleton.mpr ((hu _ hU (mem_filter.mp h1).2).trans (Prod.ext hw h).symm))
  have ht : τ.extend ρ.fixed = R.fixed := by rw [hr]; rfl
  have hs1 := hs {e} (by simp)
  have hs2 := hs (edgesAt (.inl e.1) \ {e}) fun _ h =>
    (mem_filter.mp (mem_sdiff.mp h).1).2
  cases q <;> simp only [Reads,Survives,pairMark,flip,Bool.false_eq_true,ite_false,ite_true,
    Option.isSome_some,true_and,Option.getD_some,ht,together_residual,← hr,hd,hn,hs1,hs2]
  · exact ⟨fun h => .zero (he.trans (ite_eq_right h)),fun h => he.trans (ite_eq_left (not_not.mp h))⟩
  · exact ⟨fun h => .zero (by rw [map_sub,map_one,he,ite_eq_left h,sub_self]),
      fun h => by simp [he,h]⟩

lemma free_row (R : Last a n b) (i : Fin (n+b)) (j : Fin a) (q : Bool)
    (he : S.ev z = S.ev (rename x (substar (R.residual {(R.row i,j)}))))
    (hr : R = together τ ρ) : Reads τ ρ S x (flip q z) (pairMark (R.row i,j) q) := by
  let F : Finset (E (a+b) a) := {(R.row i,j)}
  let w : Vtx (a+b) a := .inl (R.row i)
  let v : Vtx (n+b) n := .inl i
  have ha : Disjoint R.fixed (edgesAt w) := disjoint_left.mpr
    fun u hu h => R.row_free i u hu (mem_filter.mp h).2
  have hf : F ⊆ edgesAt w := singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hc : R.residual F ⊆ edgesAt v := by
    intro u hu
    have h := mem_singleton.mp (mem_preimage.mp hu)
    exact mem_filter.mpr ⟨mem_univ _,R.row.injective (congrArg Prod.fst h)⟩
  have hd : R.residual (edgesAt w \ F) = edgesAt v \ R.residual F := by
    ext u
    simp only [Restriction.residual,mem_preimage,mem_sdiff,edgesAt,mem_filter,mem_univ,true_and]
    exact and_congr_left' R.row.injective.eq_iff
  have ht : τ.extend ρ.fixed = R.fixed := by rw [hr]; rfl
  cases q
  · change Reads τ ρ S x z (some F)
    simp only [Reads,Survives,Option.isSome_some,Option.getD_some,true_and,
      together_residual,← hr,ht]
    exact ⟨fun _ => .pos v _ hc he,fun h => (h (ha.mono_right hf)).elim⟩
  · change Reads τ ρ S x (1-z) (some (edgesAt w \ F))
    simp only [Reads,Survives,Option.isSome_some,Option.getD_some,true_and,
      together_residual,← hr,ht,hd]
    exact ⟨fun _ => .neg v _ hc (by rw [map_sub,map_sub,he]),
      fun h => (h (ha.mono_right sdiff_subset)).elim⟩

end TheoremP.Mobius.NetData
