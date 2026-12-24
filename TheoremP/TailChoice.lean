module

public import TheoremP.TailBoard

@[expose] public section
/-! A single permutation making the joint codimension of the selected tail
monomials at most the sum of the weights in the switching count. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical TheoremP.Matching Real
variable {p m n j K η : ℕ} [Fact p.Prime] {H : ℝ}

lemma monomial_estimate {s r z : ℕ} (hn : 1 ≤ n) (hj : 2*j ≤ n) (hη : 1 ≤ η)
    (h : n.descFactorial j * s ≤ r*z)
    (hz : (z:ℝ) ≤ H * exp (j/(8*(η:ℝ)))) (hh : 0 ≤ H) :
    (s:ℝ) ≤ r * (H * (3/(n:ℝ))^j) := by
  have hl : (n:ℝ)/2 ≤ ((n+1-j:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n+1-j)*2 by omega)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hdim : ((n:ℝ)/2)^j ≤ (n.descFactorial j : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hl j).trans ?_
    exact_mod_cast n.pow_sub_le_descFactorial j
  have hη' : (1:ℝ) ≤ η := by exact_mod_cast hη
  have hbase : exp (1/(8*(η:ℝ))) ≤ 3/2 := by
    calc
      _ ≤ exp (1/8) := Real.exp_le_exp.mpr
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
      _ ≤ 1/(1-1/8) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 3/2 := by norm_num
  have he : exp (j/(8*(η:ℝ))) ≤ (3/2)^j := by
    rw [show (j:ℝ)/(8*(η:ℝ)) = j*(1/(8*(η:ℝ))) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase j
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : (0:ℝ) < (n:ℝ)/2) j)
  rw [mul_assoc (r:ℝ),mul_assoc H,← mul_pow,show (3:ℝ)/n*(n/2)=3/2 by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn'.ne'],mul_comm (s:ℝ)]
  refine (mul_le_mul_of_nonneg_right hdim (by positivity)).trans ?_
  exact (show (n.descFactorial j:ℝ)*s ≤ (r:ℝ)*z by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left he hh)) (by positivity))

def removal (p K : ℕ) [Fact p.Prime] (perm : Equiv.Perm (Fin n)) (X : Finset (E m n)) :=
  (R (ZMod p) (K+2*X.card)).comap (mulSet (permuteCols perm X))

def weightSum (S : Finset (Finset (E m n))) : ℝ :=
  ∑ X ∈ S, (3/(n:ℝ))^X.card

variable {W : Submodule (ZMod p) (Alg (ZMod p) m n)}

theorem tail_choice (p K : ℕ) [Fact p.Prime]
    {W : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hw : W ≤ A (ZMod p) K) (S : Finset (Finset (E m n)))
    (hn : 1 ≤ n) (hη : 1 ≤ η) (hh : 0 ≤ H)
    (hsmall : ∀ X ∈ S, IsMatching X ∧ 2*X.card ≤ n)
    (hcap : ∀ X ∈ S, (gap (A (ZMod p) (m:=m) (n:=n) (K+X.card))
      (R (ZMod p) (K+X.card)):ℝ) ≤ H * exp (X.card/(8*(η:ℝ)))) :
    ∃ perm : Equiv.Perm (Fin n), (gap W (⨅ X ∈ S, removal p K perm X):ℝ) ≤ H*weightSum S := by
  have one (X) (hx : X ∈ S) :
      (∑ perm : Equiv.Perm (Fin n), (gap W (removal p K perm X):ℝ)) ≤
      Fintype.card (Equiv.Perm (Fin n)) * (H * (3/(n:ℝ))^X.card) := by
    obtain ⟨hm,hj⟩ := hsmall X hx
    have hh' := monomial_estimate hn hj hη (all_matchings p K hw hm) (hcap X hx) hh
    simpa only [monoCost,permute_size,Nat.cast_sum,removal] using hh'
  by_contra! bad
  have hl := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty (α:=Equiv.Perm (Fin n))) (fun perm _ => bad perm)
  apply not_le.mpr hl
  calc
    _ ≤ ∑ perm : Equiv.Perm (Fin n), ∑ X ∈ S, (gap W (removal p K perm X):ℝ) :=
      sum_le_sum (fun perm _ => by exact_mod_cast gap_sum_le W S (removal p K perm))
    _ = ∑ X ∈ S, ∑ perm : Equiv.Perm (Fin n), (gap W (removal p K perm X):ℝ) := sum_comm
    _ ≤ ∑ X ∈ S, Fintype.card (Equiv.Perm (Fin n)) * (H * (3/(n:ℝ))^X.card) := sum_le_sum one
    _ = _ := by simp [weightSum,← mul_sum]

end TheoremP.Graded.Tail
