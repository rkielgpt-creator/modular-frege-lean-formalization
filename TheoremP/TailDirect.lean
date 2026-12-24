module

public import TheoremP.TailChoice

@[expose] public section
/-! A direct proof of the tail estimate. Column symmetry on the full graded
space gives the estimate for an arbitrary fixed labelling before W is chosen. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical TheoremP.Matching
variable {p m n K j : ℕ} [Fact p.Prime]

def moveEdge (π : Equiv.Perm (Fin n)) : Equiv.Perm (E m n) :=
  Equiv.prodCongr (Equiv.refl _) π

def moveVtx (π : Equiv.Perm (Fin n)) : Equiv.Perm (Vtx m n) :=
  Equiv.sumCongr (Equiv.refl _) π

lemma move_inc (π : Equiv.Perm (Fin n)) (v : Vtx m n) (e : E m n) :
    At (moveVtx π v) (moveEdge π e) ↔ At v e := by
  cases v <;> simp [At,moveVtx,moveEdge]

lemma move_back (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) :
    permuteCols π.symm (permuteCols π X) = X := by
  unfold permuteCols
  rw [image_image]
  simp [Function.comp_def]

def moveSet (π : Equiv.Perm (Fin n)) : Equiv.Perm (Finset (E m n)) where
  toFun := permuteCols π
  invFun := permuteCols π.symm
  left_inv := move_back π
  right_inv := move_back π.symm

def moveAlg (p : ℕ) (π : Equiv.Perm (Fin n)) :
    Alg (ZMod p) m n ≃ₗ[ZMod p] Alg (ZMod p) m n :=
  Finsupp.domLCongr (moveSet π)

omit [Fact p.Prime] in
lemma move_alg_symm (π : Equiv.Perm (Fin n)) :
    (moveAlg (m:=m) p π).symm = moveAlg p π.symm := by
  unfold moveAlg
  rw [Finsupp.domLCongr_symm]
  rfl

lemma move_single (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) (a : ZMod p) :
    moveAlg p π (Finsupp.single X a) = Finsupp.single (permuteCols π X) a :=
  Finsupp.domLCongr_single _ _ _

lemma move_match (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) :
    IsMatching (permuteCols π X) ↔ IsMatching X := by
  constructor
  · intro h e he f hf
    simpa using h (e.1,π e.2) (mem_image_of_mem _ he) (f.1,π f.2) (mem_image_of_mem _ hf)
  · intro h e he f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    simpa using h x hx y hy

lemma move_free (π : Equiv.Perm (Fin n)) {X : Finset (E m n)} {v : Vtx m n} (h : Free X v) :
    Free (permuteCols π X) (moveVtx π v) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact fun hh => h x hx ((move_inc π v x).mp hh)

lemma move_mono (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) (u : Alg (ZMod p) m n) :
    moveAlg p π (mulSet X u) = mulSet (permuteCols π X) (moveAlg p π u) := by
  by_cases hx : X = ∅
  · simp [hx,permuteCols,mulSet_empty]
  have hn : permuteCols π X ≠ ∅ := by simp [permuteCols,hx]
  suffices he : (moveAlg (m:=m) p π).toLinearMap.comp (mulSet X) =
      (mulSet (permuteCols π X)).comp (moveAlg p π).toLinearMap from congr($he u)
  apply Finsupp.lhom_ext
  intro M a
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,mulSet_single_ne hx,
    move_single,mulSet_single_ne hn,← show permuteCols π (M ∪ X) =
      permuteCols π M ∪ permuteCols π X by unfold permuteCols; rw [image_union],move_match]
  split <;> simp [move_single]

lemma move_rho (π : Equiv.Perm (Fin n)) (X : Finset (E m n)) (v : Vtx m n) :
    moveAlg p π (rho (ZMod p) X v) =
      rho (ZMod p) (permuteCols π X) (moveVtx π v) := by
  simp only [rho,bas,map_sub,map_sum,move_single]
  congr 1
  refine sum_nbij' (moveEdge π) (moveEdge π).symm ?_ ?_ ?_ ?_ ?_
  · intro e he
    simpa [edgesAt,move_inc] using he
  · intro e he
    rw [edgesAt,mem_filter,← move_inc π,Equiv.apply_symm_apply]
    exact ⟨mem_univ _,(mem_filter.mp he).2⟩
  · intro e _
    exact Equiv.symm_apply_apply _ _
  · intro e _
    exact Equiv.apply_symm_apply _ _
  · intro e _
    have h : permuteCols π (insert e X) = insert (moveEdge π e) (permuteCols π X) := by
      unfold permuteCols
      rw [image_insert]; rfl
    rw [xmul_single,xmul_single,← h,move_match]
    split <;> simp [move_single]

lemma move_A (π : Equiv.Perm (Fin n)) (s : ℕ) :
    (A (ZMod p) (m:=m) s).map (moveAlg p π).toLinearMap ≤ A (ZMod p) s := by
  rw [A,Submodule.map_span_le]
  rintro _ ⟨X,hX,hc,rfl⟩
  exact Submodule.subset_span ⟨_,(move_match π X).mpr hX,
    (permute_size π X).trans_le hc,move_single π X 1⟩

lemma move_R (π : Equiv.Perm (Fin n)) (s : ℕ) :
    (R (ZMod p) (m:=m) s).map (moveAlg p π).toLinearMap ≤ R (ZMod p) s := by
  rw [R,Submodule.map_span_le]
  rintro _ ⟨X,v,hX,hc,hf,rfl⟩
  exact Submodule.subset_span ⟨_,_,(move_match π X).mpr hX,
    (permute_size π X).trans_lt hc,move_free π hf,move_rho π X v⟩

lemma compare_cost (π : Equiv.Perm (Fin n)) (X : Finset (E m n))
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)} (hw : W ≤ A (ZMod p) K) :
    monoCost p K W X ≤ monoCost p K (A (ZMod p) K) (permuteCols π X) := by
  let g := moveAlg (m:=m) p π
  let C (X : Finset (E m n)) :=
    (R (ZMod p) (K+2*X.card)).comap (mulSet X)
  have h : C (permuteCols π X) ≤ (C X).map g.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    intro u hu
    simp only [C,mem_comap,permute_size,LinearEquiv.coe_coe,g,move_alg_symm] at hu ⊢
    have he := move_R π.symm (m:=m) (p:=p) (K+2*X.card)
      (show moveAlg p π.symm (mulSet (permuteCols π X) u) ∈
      (R (ZMod p) (K+2*X.card)).map (moveAlg p π.symm).toLinearMap from ⟨_,hu,rfl⟩)
    rwa [move_mono,move_back] at he
  have hW := (Submodule.map_mono (f:=g.toLinearMap) hw).trans (move_A π K)
  have eq : gap W (C X) = gap (W.map g.toLinearMap) ((C X).map g.toLinearMap) := by
    unfold gap
    rw [← Submodule.map_inf _ g.injective,g.finrank_map_eq,g.finrank_map_eq]
  change gap W (C X) ≤ gap _ (C _)
  rw [eq]
  exact (gap_mono hW).trans
    (Nat.sub_le_sub_left (Submodule.finrank_mono (inf_le_inf_left _ h)) _)

theorem monoCost_direct (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)} (hw : W ≤ A (ZMod p) K)
    {X : Finset (E m n)} (hx : IsMatching X) :
    n.descFactorial X.card * monoCost p K W X ≤
      gap (A (ZMod p) (m:=m) (n:=n) (K+X.card)) (R (ZMod p) (K+X.card)) := by
  let Y := A (ZMod p) (m:=m) (n:=n) K
  have he := all_matchings p K (show Y ≤ A (ZMod p) K from le_rfl) hx
  have hle := sum_le_sum (s:=univ) (fun π _ => compare_cost π X hw)
  rw [sum_const,card_univ,smul_eq_mul] at hle
  have h := (Nat.mul_le_mul_left _ hle).trans he
  rw [mul_left_comm] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

theorem mono_cost_bound (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)} (hw : W ≤ A (ZMod p) K)
    {η : ℕ} {H : ℝ} {X : Finset (E m n)} (hx : IsMatching X)
    (hn : 1 ≤ n) (hj : 2*X.card ≤ n) (hη : 1 ≤ η) (hh : 0 ≤ H)
    (hcap : (gap (A (ZMod p) (m:=m) (n:=n) (K+X.card))
      (R (ZMod p) (K+X.card)):ℝ) ≤ H * Real.exp (X.card/(8*(η:ℝ)))) :
    (monoCost p K W X : ℝ) ≤ H*(3/(n:ℝ))^X.card := by
  simpa using monomial_estimate (r:=1) (s:=monoCost p K W X) hn hj hη (by
    rw [one_mul]
    exact monoCost_direct p K hw hx) hcap hh

def dropTail (p K : ℕ) [Fact p.Prime] (X : Finset (E m n)) :=
  (R (ZMod p) (K+2*X.card)).comap (mulSet X)

theorem tail_direct (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hw : W ≤ A (ZMod p) K) (S : Finset (Finset (E m n)))
    {η : ℕ} {H : ℝ} (hn : 1 ≤ n) (hη : 1 ≤ η) (hh : 0 ≤ H)
    (hsmall : ∀ X ∈ S, IsMatching X ∧ 2*X.card ≤ n)
    (hcap : ∀ X ∈ S, (gap (A (ZMod p) (m:=m) (n:=n) (K+X.card))
      (R (ZMod p) (K+X.card)):ℝ) ≤ H * Real.exp (X.card/(8*(η:ℝ)))) :
    (gap W (⨅ X ∈ S, dropTail p K X):ℝ) ≤ H*weightSum S := by
  have h := gap_sum_le W S (dropTail p K)
  rw [weightSum,mul_sum]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun X hx => mono_cost_bound p K hw (hsmall X hx).1 hn (hsmall X hx).2 hη hh
    (hcap X hx)

end TheoremP.Graded.Tail
