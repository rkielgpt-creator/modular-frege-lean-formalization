module

public import TheoremP.NetFunctional

@[expose] public section
/-! An explicit least prime power for the numerical hypotheses of functional_tiles. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common Light
variable {p d n b r t η Δ L : ℕ} [Fact p.Prime]
set_option exponentiation.threshold 512

private theorem log_of_pow_bound {x C : ℕ} (hx : 0 < x) (h : x ≤ 2^C) :
    Real.log (x : ℝ) ≤ (C : ℝ) := by
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ (2:ℝ)^C := by exact_mod_cast h
  calc
    _ ≤ Real.log ((2:ℝ)^C) := Real.log_le_log hx' h'
    _ = (C:ℝ)*Real.log 2 := Real.log_pow _ _
    _ ≤ (C:ℝ)*1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)).trans (by norm_num)
    _ = _ := mul_one _

private theorem least_prime_power (p M : ℕ) [Fact p.Prime] (hM : 1 < M) :
    ∃ e : ℕ, M ≤ p^e ∧ p^e < p*M ∧ ∀ j : ℕ, M ≤ p^j → e ≤ j := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have H : ∃ e : ℕ, M ≤ p^e :=
    ⟨M, le_trans (Nat.lt_two_pow_self (n:=M)).le (Nat.pow_le_pow_left hp M)⟩
  refine ⟨Nat.find H, Nat.find_spec H, ?_, fun _ hj => Nat.find_min' H hj⟩
  have hf : M ≤ p^(Nat.find H) := Nat.find_spec H
  have he : Nat.find H ≠ 0 := by
    intro h
    rw [h,pow_zero] at hf
    omega
  have hlt : p^(Nat.find H-1) < M :=
    lt_of_not_ge (Nat.find_min H (m:=Nat.find H-1) (by omega))
  calc
    p^(Nat.find H) = p*p^(Nat.find H-1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    _ < p*M := Nat.mul_lt_mul_of_pos_left hlt (by omega)

set_option maxHeartbeats 800000 in
/-- `functional_parameters` with the cutoff factor `c` in place of `2^30`, for any
`2^26 ≤ c ≤ 2^30`.  The four numerical hypotheses need `c ≥ 2^20` (`hB`), `c ≥ 35·2^16`
(`hlog`) and `c ≥ 2^26` (`hlarge`, from `2^260 t² ≤ n`).  Constant seat, 22 Dec 2026,
`lines/L5-ac0p-frege/CONSTANTS.md` §4. -/
theorem functional_parameters_at (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : 2^26 ≤ c) (hc' : c ≤ 2^30)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1)) :
    ∃ e : ℕ,
    c*(d+1)*Δ ≤ p^e ∧ p^e < p*(c*(d+1)*Δ) ∧
    (∀ j : ℕ, c*(d+1)*Δ ≤ p^j → e ≤ j) ∧
    65536*(16*Δ) ≤ p^e ∧
    65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ) ∧
    65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ) ∧
    2^260*t^2 ≤ 2*(16384*p^e*η^2)^2 := by
  let R := rate p t
  let C := (d+1)*R
  have hp := primePred p
  have ht1 : 1 ≤ t := by omega
  have hR : 0 < R := positive ht1 p
  have hRt : t ≤ R := Nat.le_mul_of_pos_right _ hp
  have hRp : p-1 ≤ R := Nat.le_mul_of_pos_left _ ht1
  have hCR : R ≤ C := Nat.le_mul_of_pos_left _ (by omega : 0<d+1)
  have hCd : d+1 ≤ C := Nat.le_mul_of_pos_right _ hR
  have hL1 : 2^30 ≤ L := by omega
  have hη1 : 2^30 ≤ η := by
    rw [hη]
    exact le_trans hL1 (Nat.le_mul_of_pos_right _ (pow_pos hR _))
  have hΔ' : Δ = η*R := by
    rw [hΔ, hη, mul_assoc, ← pow_succ, show d-2+1=d-1 by omega]
  have hΔ1 : 2^30*t ≤ Δ := by rw [hΔ']; exact Nat.mul_le_mul hη1 hRt
  have hM1 : 2^26*Δ ≤ c*(d+1)*Δ :=
    Nat.mul_le_mul_right _ (hc.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hM2 : 2^26*((d+1)*Δ) ≤ c*(d+1)*Δ := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  obtain ⟨e,hlo,hhi,hmin⟩ := least_prime_power p (c*(d+1)*Δ) (by omega)
  have hB : 65536*(16*Δ) ≤ p^e := by omega
  refine ⟨e,hlo,hhi,hmin,hB,?_,?_,?_⟩
  · have hC2 : C < 2^C := Nat.lt_two_pow_self
    have hpow : Δ ≤ 2^(30+C+C) := by
      rw [hΔ,hL,pow_add,pow_add]
      refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ?_
      calc
        (rate p t)^(d-1) ≤ (2^R)^(d-1) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=R)).le _
        _ = 2^((d-1)*R) := by rw [Nat.mul_comm (d-1) R, pow_mul]
        _ ≤ 2^C := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : d-1 ≤ d+1))
    have harg : 2*p^e ≤ 2^(35*C) := by
      calc
        _ ≤ 2*(p*(c*(d+1)*Δ)) := Nat.mul_le_mul_left _ hhi.le
        _ ≤ 2^1*(2^C*(2^30*2^C*2^(30+C+C))) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (Nat.mul_le_mul hc' (by omega)) hpow))
        _ ≤ 2^(35*C) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlog := log_of_pow_bound (by omega : 0 < 2*p^e) harg
    push_cast at hlog ⊢
    have hroom : 65536*η*(35*C) ≤ p^e := by
      apply le_trans _ hlo
      apply le_trans _ hM2
      rw [hΔ']
      unfold C
      ring_nf
      omega
    exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) (by exact_mod_cast hroom)
  · have harg : 2*(2^r+1) ≤ 2^(r+2) := by
      have h1 : 0 < (2:ℕ)^r := by positivity
      rw [pow_add]
      omega
    have hlog := log_of_pow_bound (by positivity) harg
    push_cast at hlog ⊢
    have hroom : 65536*η*(r+2) ≤ p^e := by
      calc
        _ ≤ 65536*η*R := Nat.mul_le_mul_left _ (by omega)
        _ ≤ p^e := by rw [mul_assoc, ← hΔ']; omega
    exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) (by exact_mod_cast hroom)
  · have hb : 2^56*t ≤ p^e := by omega
    have hbase : 2^130*t ≤ 16384*p^e*η^2 := by
      calc
        _ ≤ 16384*(2^56*t)*(2^30)^2 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.pow_le_pow_left hη1 _)
    calc
      _ = (2^130*t)^2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (16384*p^e*η^2)^2 := Nat.pow_le_pow_left hbase 2
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

/-- The cutoff `2^30` used by the Tseitin, clique-minor and certificate files. -/
theorem functional_parameters (p : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1)) :
    ∃ e : ℕ,
    2^30*(d+1)*Δ ≤ p^e ∧ p^e < p*(2^30*(d+1)*Δ) ∧
    (∀ j : ℕ, 2^30*(d+1)*Δ ≤ p^j → e ≤ j) ∧
    65536*(16*Δ) ≤ p^e ∧
    65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ) ∧
    65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ) ∧
    2^260*t^2 ≤ 2*(16384*p^e*η^2)^2 :=
  functional_parameters_at p (2^30) (by norm_num) le_rfl hd ht hL hη hΔ

end TheoremP.Mobius.NetData
