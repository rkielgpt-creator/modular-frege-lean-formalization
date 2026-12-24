module

public import TheoremP.GradedParameters
public import TheoremP.GradedSystem

@[expose] public section

/-!
A prime-power choice for the two degree scales in graded evaluation.
The child scale has exponent d-1, and the full scale has exponent d.
-/

noncomputable section
namespace TheoremP.Graded
open Real ModFrege

private lemma power_above (p x : ℕ) [Fact p.Prime] (hx : 2 ≤ x) :
    ∃ a : ℕ, 1 ≤ a ∧ x ≤ p^a ∧ p^a ≤ p*x ∧ ∀ l : ℕ, x ≤ p^l → a ≤ l := by
  have h : ∃ a : ℕ, x ≤ p^a :=
    ⟨x, (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le⟩
  let a := Nat.find h
  have ha : x ≤ p^a := Nat.find_spec h
  have ha' : 1 ≤ a := by
    by_contra! h'
    rw [show a = 0 by omega, pow_zero] at ha
    omega
  refine ⟨a, ha', ha, ?_, fun _ hl => Nat.find_min' h hl⟩
  have hm : p^(a-1) < x := Nat.lt_of_not_ge
    (Nat.find_min h (m := a-1) (show a-1 < a by omega))
  calc
    p^a = p * p^(a-1) := by rw [← pow_succ', Nat.sub_add_cancel ha']
    _ ≤ p*x := Nat.mul_le_mul_left _ hm.le

private lemma log_size (r : ℕ) :
    log (2*(((2^r : ℕ) : ℝ)+1)) ≤ (r:ℝ)+2 := by
  have h : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have h2 : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  refine (Real.log_le_log (by positivity) (show 2*((2:ℝ)^r+1) ≤ 2^(r+2) by
    rw [pow_add]; linarith)).trans ?_
  rw [Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) h2

private lemma log_surplus {d : ℕ} {R p b : ℝ} (hR : 1 ≤ R) (hp : 0 < p)
    (hpR : p ≤ R) (hb : 0 < b) (hbound : b ≤ 2^30*((d:ℝ)+1)*p*R^d) :
    log (2*b) ≤ 64*((d:ℝ)+1)*R := by
  have hR₀ : 0 < R := by linarith
  have h2 : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hd := Real.log_le_sub_one_of_pos (show 0 < (d:ℝ)+1 by positivity)
  have hp' := Real.log_le_sub_one_of_pos hp
  have hR' := Real.log_le_sub_one_of_pos hR₀
  refine (Real.log_le_log (by positivity : 0 < 2*b)
    (mul_le_mul_of_nonneg_left hbound (by norm_num))).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hp.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num
  have d0 : 0 ≤ (d:ℝ) := by positivity
  linarith only [h2, hd, hp', hpR, hR, d0, mul_le_mul_of_nonneg_left hR' d0,
    mul_le_mul_of_nonneg_left hR d0]

private lemma board_bound {d R b p : ℕ} (hd : 1 ≤ d)
    (hb : b ≤ 2^30*(d+1)*p*R^d) :
    2*(16384*b*(R^(d-1))^2)^2 ≤ 2^89*(d+1)^2*p^2*R^(6*d-4) := by
  calc
    _ ≤ 2*(16384*(2^30*(d+1)*p*R^d)*(R^(d-1))^2)^2 := by gcongr
    _ = 2^89*(d+1)^2*p^2*R^(6*d-4) := by
      rw [show 6*d-4 = (d + (d-1)*2)*2 by omega, pow_mul, pow_add, pow_mul]
      ring

/-- A single surplus satisfying the three hypotheses of graded_caps.
The resulting number of holes is polynomial of degree 6d-4 in the rate. -/
theorem graded_scale (p : ℕ) [Fact p.Prime] (d r : ℕ) (hd : 1 ≤ d) :
    let η := budget p (6*(r+1)) (d-1)
    let Δ := budget p (6*(r+1)) d
    ∃ a : ℕ, 1 ≤ a ∧ 65536*(16*Δ) ≤ p^a ∧
      65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ) ∧
      65536*(η:ℝ)*Real.log (2*(((2^r : ℕ) : ℝ)+1)) ≤ ((p^a : ℕ) : ℝ) ∧
      p^a ≤ 2^30*(d+1)*p*Δ ∧
      2*(16384*p^a*η^2)^2 ≤ 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) ∧
      (∀ l : ℕ, 2^30*(d+1)*Δ ≤ p^l → a ≤ l) := by
  intro η Δ
  let R := rate p (6*(r+1))
  have hpp := primePred p
  have hR : 6*(r+1) ≤ R := Nat.le_mul_of_pos_right _ hpp
  have hp : p ≤ R := by
    have := Nat.mul_le_mul_right (p-1) (show 6 ≤ 6*(r+1) by omega)
    unfold R rate
    omega
  have hΔ : 1 ≤ Δ := budget_one (by omega) p _
  have hfact : Δ = R * η := by
    change R^d = R * R^(d-1)
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hscale : Δ ≤ (d+1)*Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hx : 2 ≤ 2^30*(d+1)*Δ := by
    rw [mul_assoc]
    omega
  obtain ⟨a,ha,hlo,hhi,hmin⟩ := power_above p _ hx
  have hup : p^a ≤ 2^30*(d+1)*p*Δ := by
    calc
      _ ≤ p * (2^30*(d+1)*Δ) := hhi
      _ = _ := by ring
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb₀ : 0 < ((p^a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos a)
  have hupr : ((p^a : ℕ) : ℝ) ≤ 2^30*((d:ℝ)+1)*(p:ℝ)*(R:ℝ)^d := by
    exact_mod_cast hup
  have hl := log_surplus hr hp₀ (by exact_mod_cast hp) hb₀ hupr
  have hs : log (2*(((2^r : ℕ) : ℝ)+1)) ≤ 64*((d:ℝ)+1)*R := by
    have h' : (r:ℝ)+2 ≤ R := by exact_mod_cast (show r+2 ≤ R by omega)
    refine (log_size r).trans (h'.trans ?_)
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hnum : 65536*(η:ℝ)*(64*((d:ℝ)+1)*R) ≤ ((p^a : ℕ) : ℝ) := by
    have hlo' : (2:ℝ)^30*((d:ℝ)+1)*Δ ≤ ((p^a : ℕ) : ℝ) := by exact_mod_cast hlo
    refine le_trans ?_ hlo'
    rw [hfact, Nat.cast_mul]
    have hnn : 0 ≤ ((d:ℝ)+1)*R*η := by positivity
    linarith only [hnn]
  refine ⟨a, ha, ?_, ?_, ?_, hup, board_bound hd hup, hmin⟩
  · rw [mul_assoc] at hlo
    omega
  · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hnum
  · exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans hnum

end TheoremP.Graded
