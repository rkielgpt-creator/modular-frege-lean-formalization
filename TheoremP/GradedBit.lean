module

public import TheoremP.GradedBoard
public import TheoremP.BitPHP

@[expose] public section

/-!
# Filtered matching systems for the tight binary encoding

The bit images are exact idempotents by orthogonality.  To test a binary
clause, multiply by one unary edge for each disagreeing address, then sum
the row equation.  This gives the same input degree budget for every width.
-/
noncomputable section

namespace TheoremP.Graded
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset BitPHP

variable {p m : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

lemma cube_hom {σ : Type} [Finite σ] (T : Poly p σ →ₐ[ZMod p] Module.End (ZMod p) V)
    (hi : ∀ i, T (X i) * T (X i) = T (X i))
    (f : Poly p σ)
    (hf : ∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → eval x f = 0) : T f = 0 := by
  obtain ⟨h, -, hfh⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset (ZMod p))) (fun _ => by simp) f (fun x hx => hf x fun i => by
      rcases mem_insert.mp (hx i) with h0 | h1
      · rw [h0, mul_zero]
      · rw [mem_singleton.mp h1, mul_one])
  have hP : ∀ i, T (∏ r ∈ ({0, 1} : Finset (ZMod p)), (X i - C r)) = 0 := by
    intro i
    rw [prod_pair zero_ne_one, C_0, C_1, sub_zero, map_mul, map_sub, map_one,
      mul_sub, hi, mul_one, sub_self]
  rw [hfh, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [smul_eq_mul, map_mul, hP, mul_zero]

section
variable {S : System p (Var (2 ^ m)) V}

lemma row_X_idem (S : System p (Var (2 ^ m)) V) (x : Var (2 ^ m)) :
    S.ev (X x * X x) = S.ev (X x) := by
  have e := S.cube (X x * X x - X x) (by intro f hf; simp [hf])
  rwa [map_sub, sub_eq_zero] at e

lemma pick_bit (h : RowLaws S) (i : Fin (2^m+1)) (c : Fin (2^m)) (b : Fin m) :
    S.ev (X (i,c) * bitSubst (i,b)) =
      if bits c b = 1 then S.ev (X (i,c)) else 0 := by
  rw [bitSubst_eq, Finset.mul_sum, map_sum]
  have hterm : ∀ a, S.ev (X (i,c) * X (i,a)) = if c=a then S.ev (X (i,c)) else 0 := by
    intro a
    split_ifs with he
    · subst a
      exact row_X_idem S _
    · exact h.func i c a he
  simp [hterm, holesWith, sum_ite_eq]

lemma bit_idem (h : RowLaws S) (y : BVar m) :
    S.ev (bitSubst y) * S.ev (bitSubst y) = S.ev (bitSubst y) := by
  rcases y with ⟨i,b⟩
  rw [← map_mul]
  rw [bitSubst_eq, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [← bitSubst_eq, pick_bit h, ite_eq_left (mem_filter.mp hc).2]

lemma bit_deg (z : Poly p (BVar m)) :
    (bind₁ bitSubst z).totalDegree ≤ z.totalDegree := by
  have h : ∀ y : BVar m, (bitSubst (p:=p) y).totalDegree ≤ 1 :=
    fun _ => totalDegree_sum_X _ id
  simpa using Subst.totalDegree_bind₁_le _ h z

def asBits (h : RowLaws S) : System p (BVar m) V where
  A := S.A
  R := S.R
  ev := S.ev.comp (bind₁ bitSubst)
  monoA := S.monoA
  monoR := S.monoR
  sub := S.sub
  raiseA := by
    intro i j f v hdeg hv
    exact S.raiseA ((bit_deg f).trans hdeg) hv
  raiseR := by
    intro i j f v hdeg hv
    exact S.raiseR ((bit_deg f).trans hdeg) hv
  cube := cube_hom _ (by intro y; simp only [AlgHom.comp_apply, bind₁_X_right]; exact bit_idem h y)

lemma pick_disagree (h : RowLaws S) (i : Fin (2^m+1)) (c : Fin (2^m))
    (a : Fin m → Fin 2) (b : Fin m) (hne : bits c b ≠ a b) :
    S.ev (X (i,c) * bind₁ bitSubst (litVal p (bitLit i a b))) = S.ev (X (i,c)) := by
  unfold litVal bitLit
  by_cases ha : a b = 0
  · have hc : bits c b = 1 := (fin2_one_iff _).mpr (ha ▸ hne)
    simp only [ha, decide_true, ite_true, bind₁_X_right]
    rw [pick_bit h, ite_eq_left hc]
  · have hc : bits c b ≠ 1 := by rwa [← (fin2_one_iff _).mpr ha]
    have hd : decide (a b = 0) = false := by simp [ha]
    simp only [hd, Bool.false_eq_true, ite_false, map_sub, map_one, bind₁_X_right]
    rw [mul_sub, mul_one, map_sub, pick_bit h, ite_eq_right hc, sub_zero]

lemma concentrate (h : RowLaws S) (i : Fin (2^m+1)) (a : Fin m → Fin 2)
    (u : ℕ) (v : V) (hv : v ∈ S.A 0)
    (z : Poly p (BVar m)) (hz : z.totalDegree ≤ u)
    (hl : ∀ b, (asBits h).ev (z * litVal p (bitLit i a b)) v ∈ S.R (2*u)) :
    S.ev (X (i, finFunctionFinEquiv a)) ((asBits h).ev z v) - (asBits h).ev z v
      ∈ S.R (2*u+1) := by
  let w := (asBits h).ev z v
  have hw : w ∈ S.A u := by
    have hm := (asBits h).raiseA hz hv
    rw [zero_add] at hm
    exact hm
  have htotal := h.row i u w hw
  rw [map_sub, map_sum, map_one, LinearMap.sub_apply, LinearMap.sum_apply,
      Module.End.one_apply] at htotal
  set c₀ := finFunctionFinEquiv a
  have hrest : (∑ c ∈ univ.erase c₀, S.ev (X (i,c)) w) ∈ S.R (2*u+1) := by
    refine Submodule.sum_mem _ fun c hc => ?_
    have hne : BitPHP.bits c ≠ a := by
      intro he
      apply (mem_erase.mp hc).1
      change c = finFunctionFinEquiv a
      rw [← he]
      exact (finFunctionFinEquiv.apply_symm_apply c).symm
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hne
    have ht := S.raiseR (f := X (i,c)) (j := 1) (by simp [totalDegree_X]) (hl b)
    change S.ev (X (i,c)) (S.ev (bind₁ bitSubst (z * litVal p (bitLit i a b))) v)
        ∈ S.R (2*u+1) at ht
    rw [map_mul, mul_comm (bind₁ bitSubst z), ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
      map_mul S.ev, pick_disagree h _ _ _ _ hb, Module.End.mul_apply] at ht
    exact ht
  rw [← sum_erase_add _ _ (mem_univ c₀), add_sub_assoc] at htotal
  exact (Submodule.add_mem_iff_right _ hrest).mp
    (S.monoR (by omega : u+1 ≤ 2*u+1) htotal)

theorem bits_input (h : RowLaws S) : (asBits h).Input (bitPHP m) := by
  rintro C ⟨i,i',a,hne,rfl⟩ u hu v hv z hz hl
  have h1 := concentrate h i a u v hv z hz
    (fun b => hl _ (mem_union_left _ (mem_image_of_mem _ (mem_univ b))))
  have h2 := concentrate h i' a u v hv z hz
    (fun b => hl _ (mem_union_right _ (mem_image_of_mem _ (mem_univ b))))
  have h3 := S.raiseR (f := X (i,finFunctionFinEquiv a)) (j := 1)
    (by simp [totalDegree_X]) h2
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, h.coll i i' _ hne,
    LinearMap.zero_apply, zero_sub, Submodule.neg_mem_iff] at h3
  have h4 := (Submodule.sub_mem_iff_right _ h3).mp
    (S.monoR (show 2*u+1 ≤ 2*u+1+1 by omega) h1)
  exact S.monoR (show 2*u+1+1 ≤ 4*u by omega) h4

end

theorem board_bit (p : ℕ) [Fact p.Prime] (n b K k m : ℕ)
    (hkn : k*n ≤ 2^m) (hB : 1 ≤ k*b) :
    ∃ S : System p (BVar m) (Alg (ZMod p) (n+b) n),
      (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = R (ZMod p) (K+s)) ∧ S.Input (bitPHP m) := by
  obtain ⟨S,hA,hR,h⟩ := board_rows p n b K k (Fin (2^m+1)) (Fin (2^m))
    (by simpa using hkn) (by simpa using hB)
  exact ⟨asBits h, hA, hR, bits_input h⟩

end TheoremP.Graded
