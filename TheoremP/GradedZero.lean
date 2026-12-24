module

public import TheoremP.GradedAssignment

@[expose] public section

/-! An evaluation at a single vector, with the cost of each inference
explicit. Each step returns to level 2Δ via the gate-specific implication. -/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d t Δ D : ℕ} {E : System p σ V} {v : V} {G : Net p σ ι d}

def ZeroAt (E : System p σ V) (v : V) (i : ℕ) (f : Poly p σ) : Prop :=
  E.ev f v ∈ E.R i

namespace ZeroAt
variable {i j a : ℕ} {x y : Poly p σ}
lemma up (h : ZeroAt E v i x) (le : i ≤ j) : ZeroAt E v j x := E.monoR le h
lemma cube (h : ∀ u : σ → ZMod p, (∀ k, u k*u k=u k) → eval u x = 0) :
    ZeroAt E v i x := by simp [ZeroAt,E.cube _ h]
lemma add (h : ZeroAt E v i x) (g : ZeroAt E v i y) : ZeroAt E v i (x+y) := by
  simpa only [ZeroAt,map_add,LinearMap.add_apply] using (E.R i).add_mem h g
lemma sub (h : ZeroAt E v i x) (g : ZeroAt E v i y) : ZeroAt E v i (x-y) := by
  simpa only [ZeroAt,map_sub,LinearMap.sub_apply] using (E.R i).sub_mem h g
lemma left (h : ZeroAt E v i x) (hy : y.totalDegree ≤ a) (fit : i+a ≤ j) :
    ZeroAt E v j (y*x) := by
  rw [ZeroAt,map_mul,Module.End.mul_apply]
  exact E.monoR fit (E.raiseR hy h)
lemma right (h : ZeroAt E v i x) (hy : y.totalDegree ≤ a) (fit : i+a ≤ j) :
    ZeroAt E v j (x*y) := by rw [mul_comm]; exact h.left hy fit
lemma split (h : ZeroAt E v i (x*y)) (g : ZeroAt E v i (x*(1-y))) : ZeroAt E v i x := by
  have he := h.add g
  rwa [← mul_add,add_sub_cancel,mul_one] at he
lemma sum {J : Type} {s : Finset J} {f : J → Poly p σ}
    (h : ∀ j ∈ s, ZeroAt E v i (f j)) : ZeroAt E v i (∑ j ∈ s, f j) := by
  rw [ZeroAt,map_sum,LinearMap.sum_apply]
  exact (E.R i).sum_mem h

lemma prod_join {J : Type} {s : Finset J} {f : J → Poly p σ}
    (hk : ∀ j ∈ s, ZeroAt E v i (x*f j)) (hd : ∀ j ∈ s, (f j).totalDegree ≤ a)
    (fit : i+(s.card-1)*a ≤ j) : ZeroAt E v j (x*(1-∏ j ∈ s, (1-f j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sub_self,mul_zero]; exact cube (by simp)
  | @insert l s h ih =>
    rw [card_insert_of_notMem h, Nat.add_sub_cancel] at fit
    have hle := Nat.mul_le_mul_right a (Nat.sub_le s.card 1)
    rw [prod_insert h]
    have hh (k) (he : k ∈ s) := hd k (mem_insert_of_mem he)
    have h₁ := ih (fun k he => hk k (mem_insert_of_mem he)) hh (by omega)
    have h₂ := (hk l (mem_insert_self _ _)).right
      (deg_prod (s:=s) (f:=fun k => 1-f k) (fun k he => deg_neg (hh k he)))
      (show i+s.card*a ≤ j by omega)
    rw [show x*(1-(1-f l)*∏ k ∈ s, (1-f k)) =
      x*(1-∏ k ∈ s, (1-f k)) + x*f l*(∏ k ∈ s, (1-f k)) by ring]
    exact h₁.add h₂

lemma join {J : Type} [Fintype J] {g : J → Poly p σ}
    (hk : ∀ k, ZeroAt E v i (x*g k)) (hg : ∀ k, (g k).totalDegree ≤ a)
    (ht : 1 ≤ t) (fit : rate p t*a ≤ Δ) (c : Fin t → J → ZMod p) :
    ZeroAt E v (i+Δ) (x*(1-approx g c)) := by
  have he : t*((p-1)*a) ≤ Δ := by rwa [← mul_assoc]
  have hp := primePred p
  have hh (l : Fin t) : ZeroAt E v i (x * mix g (c l)) := by
    rw [mix,Finset.mul_sum]
    apply sum
    intro k _
    rw [mul_left_comm]
    exact (hk k).left (a:=0) (by simp) (by omega)
  unfold approx
  refine prod_join (i:=i+(p-1)*a) (a:=(p-1)*a) ?_ ?_ ?_
  · intro l _
    rw [show p-1=p-2+1 by omega, pow_succ',← mul_assoc]
    exact (hh l).right ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (deg_mix _ hg))) (Nat.add_le_add_left (Nat.mul_le_mul_right a (by omega)) i)
  · intro l _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (deg_mix _ hg))
  · rw [card_univ,Fintype.card_fin]
    rw [show t = t-1+1 by omega, Nat.succ_mul] at he
    omega
end ZeroAt

end TheoremP.Graded
