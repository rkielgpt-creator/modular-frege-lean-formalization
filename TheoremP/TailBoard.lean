module

public import TheoremP.TailAverage
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! Realize packet and common relabelling on actual board monomials. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical TheoremP.Matching
variable {p m n j K : ℕ} [Fact p.Prime]

def footprint (u : Fin j ↪ Fin m) (v : Fin j ↪ Fin n) : Finset (E m n) :=
  univ.image (fun i => (u i,v i))

lemma footprint_card (u : Fin j ↪ Fin m) (v : Fin j ↪ Fin n) :
    (footprint u v).card = j := by
  have h : Function.Injective (fun i => (u i,v i)) :=
    fun _ _ he => u.injective (Prod.mk.inj he).1
  rw [footprint,card_image_of_injective _ h,card_univ,Fintype.card_fin]

lemma footprint_disjoint (u : Fin j ↪ Fin m) (v w : Fin j ↪ Fin n) (h : v ≠ w) :
    ¬ IsMatching (footprint u v ∪ footprint u w) := by
  intro hs
  apply h
  ext i
  have e := hs (u i,v i) (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    (u i,w i) (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  exact congrArg Fin.val (e.mp rfl)

lemma kill_invalid {X : Finset (E m n)} (h : ¬ IsMatching X) :
    mulSet (K:=ZMod p) X = 0 := by
  have hn : X ≠ ∅ := by intro e; apply h; subst X; simp [IsMatching]
  apply Finsupp.lhom_ext
  intro M a
  rw [mulSet_single_ne hn,ite_eq_right (fun h' => h (h'.mono subset_union_right))]
  rfl

def monoCost (p K : ℕ) [Fact p.Prime] (W : Submodule (ZMod p) (Alg (ZMod p) m n))
    (X : Finset (E m n)) : ℕ :=
  gap W ((R (ZMod p) (K+2*X.card)).comap (mulSet X))

theorem board_packet (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hw : W ≤ A (ZMod p) K) (u : Fin j ↪ Fin m) :
    ∑ v : Fin j ↪ Fin n, monoCost p K W (footprint u v) ≤
      gap (A (ZMod p) (m:=m) (n:=n) (K+j)) (R (ZMod p) (K+j)) := by
  let X := fun v : Fin j ↪ Fin n => mulSet (K:=ZMod p) (footprint u v)
  have raise (v : Fin j ↪ Fin n) : Raises (K:=ZMod p) j (X v) := by
    have h := raises_mulSet (K:=ZMod p) (footprint u v)
    rwa [footprint_card] at h
  simp only [monoCost,footprint_card]
  apply packet W _ _ _ X
  · rintro v _ ⟨y,hy,rfl⟩
    exact (raise v K y).1 (hw hy)
  · intro v y hy
    rw [mem_comap,show K+2*j=K+j+j by omega]
    exact (raise v (K+j) y).2 hy
  · intro v y
    unfold X
    rw [← LinearMap.comp_apply,mulSet_union,union_idempotent]
  · intro v w h y
    unfold X
    rw [← LinearMap.comp_apply,mulSet_union,kill_invalid (footprint_disjoint u v w h)]
    rfl

def permEmbedding (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin j ↪ Fin n) where
  toFun v := v.trans π.toEmbedding
  invFun v := v.trans π.symm.toEmbedding
  left_inv v := by ext; simp
  right_inv v := by ext; simp

lemma transitive (v w : Fin j ↪ Fin n) :
    ∃ e : Equiv.Perm (Equiv.Perm (Fin n)), ∀ π, permEmbedding (e π) v = permEmbedding π w := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair v w v.injective w.injective
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun π => τ.trans π
      invFun := fun π => τ.symm.trans π
      left_inv := by intro π; ext; simp
      right_inv := by intro π; ext; simp }
  refine ⟨e,?_⟩
  intro π
  ext i
  simp [permEmbedding,e,hτ]

theorem board_average (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hw : W ≤ A (ZMod p) K) (u : Fin j ↪ Fin m) (v : Fin j ↪ Fin n) :
    n.descFactorial j * (∑ π : Equiv.Perm (Fin n),
      monoCost p K W (footprint u (permEmbedding π v))) ≤
      Fintype.card (Equiv.Perm (Fin n)) *
        gap (A (ZMod p) (m:=m) (n:=n) (K+j)) (R (ZMod p) (K+j)) := by
  have h := equal_average (fun w => monoCost p K W (footprint u w))
    permEmbedding v (transitive v)
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (board_packet p K hw u))

def permuteCols (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) :=
  X.image (fun e => (e.1,π e.2))

lemma permute_size (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) :
    (permuteCols π X).card = X.card := by
  apply card_image_of_injective
  intro x y h
  exact Prod.ext (Prod.mk.inj h).1 (π.injective (Prod.mk.inj h).2)

lemma permute_footprint (π : Equiv.Perm (Fin n)) (u : Fin j ↪ Fin m)
    (v : Fin j ↪ Fin n) :
    permuteCols π (footprint u v) = footprint u (permEmbedding π v) := by
  unfold permuteCols footprint
  rw [image_image]
  rfl

lemma as_footprint (X : Finset (E m n)) (h : IsMatching X) :
    ∃ u : Fin X.card ↪ Fin m, ∃ v : Fin X.card ↪ Fin n, X = footprint u v := by
  let t := X.equivFin.symm
  let u : Fin X.card ↪ Fin m := {
    toFun i := (t i).val.1
    inj' := by
      intro i j he
      apply t.injective
      exact Subtype.ext (Prod.ext he ((h _ (t i).property _ (t j).property).mp he)) }
  let v : Fin X.card ↪ Fin n := {
    toFun i := (t i).val.2
    inj' := by
      intro i j he
      apply t.injective
      exact Subtype.ext (Prod.ext ((h _ (t i).property _ (t j).property).mpr he) he) }
  refine ⟨u,v,?_⟩
  ext x
  constructor
  · intro hx
    refine mem_image.mpr ⟨t.symm ⟨x,hx⟩,mem_univ _,?_⟩
    change (t (t.symm ⟨x,hx⟩)).val = _
    rw [Equiv.apply_symm_apply]
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (t i).property

theorem all_matchings (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hw : W ≤ A (ZMod p) K) {X : Finset (E m n)} (h : IsMatching X) :
    n.descFactorial X.card * (∑ π : Equiv.Perm (Fin n),
      monoCost p K W (permuteCols π X)) ≤
      Fintype.card (Equiv.Perm (Fin n)) *
        gap (A (ZMod p) (m:=m) (n:=n) (K+X.card)) (R (ZMod p) (K+X.card)) := by
  obtain ⟨u,v,he⟩ := as_footprint X h
  have eq (π : Equiv.Perm (Fin n)) : permuteCols π X = footprint u (permEmbedding π v) :=
    (congrArg (permuteCols π) he).trans (permute_footprint π u v)
  simp_rw [eq]
  exact board_average p K hw u v

end TheoremP.Graded.Tail
