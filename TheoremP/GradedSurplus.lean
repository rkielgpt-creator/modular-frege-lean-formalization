module

public import TheoremP.GradedMain

@[expose] public section

/-!
Explicit size bounds for arbitrary positive surplus, with and without hole
totalities. The onto estimate uses the largest p-power dividing the surplus.
-/

noncomputable section
namespace TheoremP.Graded
open ModFrege Real

lemma root_bound {x c : ℝ} {R e : ℕ}
    (hx : 0 ≤ x) (hc : 0 < c) (he : e ≠ 0) (h : x ≤ c*(R:ℝ)^e) :
    (x/c)^((e:ℝ)⁻¹) ≤ (R:ℝ) := by
  have hdiv : x/c ≤ (R:ℝ)^e := (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact h)
  have hroot := Real.rpow_le_rpow (div_nonneg hx hc.le) hdiv
    (by positivity : (0:ℝ) ≤ (e:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) he] at hroot

lemma invert_rate {p : ℕ} [Fact p.Prime] {σ : Type}
    {F : CNF σ} {l : ModTree.Script p σ} (href : ModTree.Refutes F l) {x : ℝ}
    (fail : ∀ r : ℕ, ModTree.size l < 2^r → x ≤ (rate p (6*(r+1)) : ℝ)) :
    exp (x / (12*(p:ℝ)) - 1) ≤ (ModTree.size l : ℝ) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hl : 1 ≤ ModTree.size l := by
    obtain ⟨pre, he⟩ := href.2
    rw [he]
    simp [ModTree.size, ModTree.Tree.size]
  let u := Nat.log 2 (ModTree.size l)
  have hL : 0 < (ModTree.size l : ℝ) := Nat.cast_pos.mpr hl
  have hlow : 2^u ≤ ModTree.size l := Nat.pow_log_le_self 2 (by omega)
  have hhigh : ModTree.size l < 2^(u+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have half : 1/2 ≤ log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have hlog : (u:ℝ)*log 2 ≤ log (ModTree.size l) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlow)
  have hu : 6*((u:ℝ)+1+1) ≤ 12*(log (ModTree.size l)+1) := by
    linarith only [hlog, mul_le_mul_of_nonneg_left half (show 0 ≤ (u:ℝ) by positivity)]
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log hL)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  refine (fail (u+1) hhigh).trans ?_
  unfold rate
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]
  norm_num
  calc
    _ ≤ 6*((u:ℝ)+1+1)*p := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le p 1) (by positivity)
    _ ≤ 12*(log (ModTree.size l)+1)*p := mul_le_mul_of_nonneg_right hu hp.le
    _ = _ := by ring

variable {p d N B : ℕ} [Fact p.Prime]

/-- Every refutation of any subfamily of the functional clauses satisfies
the size bound for arbitrary positive surplus. -/
theorem surplus_size (hd : 1 ≤ d) (hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) :
    exp (min
      (((N:ℝ)/(2^90*((d:ℝ)+1)^2*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹))
      (((N:ℝ)/(2^60*((d:ℝ)+1)*(p:ℝ)*(B:ℝ))) ^ (((5*d-4 : ℕ) : ℝ)⁻¹))
      / (12*(p:ℝ)) - 1) ≤ (ModTree.size l : ℝ) := by
  apply invert_rate href
  intro r hlarge
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have hcost : N < tightCost p d r + B*unitCost p d r := by
    apply Nat.lt_of_not_ge
    intro h
    exact (not_lt_of_ge hlarge.le) (surplus hd h hF l hdep href)
  by_cases h : N < 2*tightCost p d r
  · refine (min_le_left _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : N ≤ 2^90*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) := by
      refine h.le.trans_eq ?_
      unfold tightCost
      ring
    exact_mod_cast h'
  · refine (min_le_right _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : N ≤ 2^60*(d+1)*p*B*(rate p (6*(r+1)))^(5*d-4) := by
      refine (show N ≤ 2*(B*unitCost p d r) by omega).trans_eq ?_
      unfold unitCost
      ring
    exact_mod_cast h'

/-- For onto functional clauses the p-part of B bounds the available
surplus. Divisibility removes the cost of an incomplete copy. -/
theorem onto_size (hd : 1 ≤ d) (hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) :
    let q := p^(padicValNat p B)
    exp (min
      (((q:ℝ)/(2^30*((d:ℝ)+1))) ^ ((d:ℝ)⁻¹))
      (((N:ℝ)/(2^59*((d:ℝ)+1)*(p:ℝ)*(B:ℝ))) ^ (((5*d-4 : ℕ) : ℝ)⁻¹))
      / (12*(p:ℝ)) - 1) ≤ (ModTree.size l : ℝ) := by
  intro q
  apply invert_rate href
  intro r hlarge
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  by_cases h : threshold p d r ≤ q
  · have hn : N < B*unitCost p d r := by
      apply Nat.lt_of_not_ge
      intro hN
      exact (not_lt_of_ge hlarge.le) (onto hd hN h hF l hdep href)
    refine (min_le_right _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : N ≤ 2^59*(d+1)*p*B*(rate p (6*(r+1)))^(5*d-4) := by
      refine hn.le.trans_eq ?_
      unfold unitCost
      ring
    exact_mod_cast h'
  · refine (min_le_left _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : q ≤ 2^30*(d+1)*(rate p (6*(r+1)))^d := (Nat.lt_of_not_ge h).le
    exact_mod_cast h'

end TheoremP.Graded
