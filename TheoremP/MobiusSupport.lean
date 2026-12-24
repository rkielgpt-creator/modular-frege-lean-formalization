module

public import TheoremP.MobiusTrunc

@[expose] public section
/-!
Filtered support reduction on the actual matching algebra. The reconstruction
identity is an operator equality, so no level is charged to reconstructing it.
Only matching monomials of size at most the original degree occur.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p k D s : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {P : Poly p (E m n)} {v : Alg (ZMod p) m n} {z : Poly p σ}

def EdgeMap (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) : Prop :=
  ∀ e, S.ev (X (x e)) = xmul (ZMod p) e

lemma EdgeMap.ev_mon (hx : EdgeMap S x) (T : Finset (E m n)) :
    S.ev (rename x (mon T)) = mulSet T := by
  unfold mon
  induction T using Finset.induction_on with
  | empty => rw [prod_empty,map_one,map_one,mulSet_empty]; rfl
  | @insert e T he ih =>
    rw [prod_insert he, map_mul, map_mul, rename_X, hx e, ih, mulSet_insert]; rfl

lemma EdgeMap.ev_nonmatching (hx : EdgeMap S x) {T : Finset (E m n)} (ht : ¬ IsMatching T) :
    S.ev (rename x (mon T)) = 0 := by
  have hT : T ≠ ∅ := by rintro rfl; exact ht (by simp [IsMatching])
  rw [hx.ev_mon]
  apply Finsupp.lhom_ext
  intro M c
  rw [mulSet_single_ne hT, ite_eq_right, LinearMap.zero_apply]
  exact fun hm => ht (hm.mono subset_union_right)

lemma ev_rebuild (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ)
    (P : Poly p (E m n)) :
    S.ev (rename x P) = S.ev (rename x (rebuild (table P))) := by
  rw [← sub_eq_zero, ← map_sub S.ev]
  apply S.cube
  intro u hu
  rw [map_sub, eval_rename, eval_rename, eval_rebuild P (u := u ∘ x) (fun i => hu (x i)), sub_self]

/-- Matching identities on sets of size at most D are exact operator identities. -/
theorem EdgeMap.identity (hx : EdgeMap S x) (hd : P.totalDegree ≤ D)
    (h : ∀ T, IsMatching T → T.card ≤ D → table P T = 0) :
    S.ev (rename x P) = 0 := by
  rw [ev_rebuild S x P, rebuild, map_sum, map_sum]
  apply sum_eq_zero
  intro T _
  by_cases ht : IsMatching T
  · have hz : wt (table P) T = 0 := by
      by_cases hT : T.card ≤ D
      · by_contra hw
        obtain ⟨U,hU,hne⟩ := wt_witness hw
        exact hne (h _ (ht.mono hU) ((card_le_card hU).trans hT))
      · exact wt_degree (by omega)
    rw [hz,map_zero,zero_mul,map_zero,map_zero]
  · rw [map_mul,map_mul,hx.ev_nonmatching ht,mul_zero]

/-- A sufficient certificate for a polynomial with arbitrary external multiplier.
Only matching T whose lower interval contains a nonzero test need certificates. -/
theorem EdgeMap.supported (hx : EdgeMap S x) (hd : P.totalDegree ≤ D)
    (h : ∀ T, IsMatching T → T.card ≤ D → (∃ U ⊆ T, table P U ≠ 0) →
      ZeroAt S v s (z * rename x (mon T))) :
    ZeroAt S v s (z * rename x P) := by
  suffices hr : ZeroAt S v s (z * rename x (rebuild (table P))) by
    rwa [ZeroAt, map_mul, ev_rebuild S x P, ← map_mul]
  rw [rebuild, map_sum, Finset.mul_sum]
  apply ZeroAt.sum
  intro T _
  by_cases ht : IsMatching T
  · by_cases hw : wt (table P) T = 0
    · simp [hw, ZeroAt]
    have hT : T.card ≤ D := by
      by_contra! he
      exact hw (wt_degree (by omega))
    rw [map_mul, rename_C, mul_comm (C _), ← mul_assoc]
    exact (h T ht hT (wt_witness hw)).right (totalDegree_C _).le (by omega)
  · rw [ZeroAt, map_mul, map_mul, map_mul, hx.ev_nonmatching ht]
    simp

omit [Fact p.Prime] in
lemma mon_split {U T : Finset (E m n)} (hu : U ⊆ T) :
    (mon T : Poly p (E m n)) = mon U * mon (T \ U) := by
  unfold mon
  have hd : Disjoint U (T \ U) := disjoint_left.mpr fun _ h h2 => (mem_sdiff.mp h2).2 h
  rw [← prod_union hd, union_sdiff_of_subset hu]

lemma mon_lift {a b : ℕ} {U T : Finset (E m n)} (hu : U ⊆ T)
    (h : ZeroAt S v a (rename x (mon U))) (fit : a + (T.card - U.card) ≤ b) :
    ZeroAt S v b (rename x (mon T)) := by
  rw [mon_split hu,map_mul]
  exact h.right ((totalDegree_rename_le _ _).trans (mon_degree _))
    (by rw [card_sdiff_of_subset hu]; exact fit)

end TheoremP.Mobius
