module

public import TheoremP.PrimeParameters
public import TheoremP.PrimeLoss

@[expose] public section

/-!
# From the explicit Plancherel′ bound to the γ < 1/8 parameter range

Set δ = (1/2 − 2α − β)/4 and y = N^δ. For large N, the cap satisfies
B y³ ≤ T τ² and 1 ≤ B τ. The scalar comparison then leaves
exp(−T τ³/32) ≤ exp(−N^(1/2−3α)/64).
-/

noncomputable section
namespace TheoremP
open Real Filter Classical ModFrege

namespace PrimeTilt

-- The elementary cap estimates from CitedPlancherel, where they are private.
private lemma cap_bound (p L D : ℕ) [Fact p.Prime] :
    capB p L D ≤ p * (L+D+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have H : ∃ k, L + D < p^k := ⟨L + D, Nat.lt_pow_self hp⟩
  change p ^ Nat.find H ≤ _
  cases he : Nat.find H with
  | zero => rw [pow_zero]; exact Nat.succ_le_of_lt (by positivity)
  | succ k =>
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    have hm := Nat.find_min H (m := k) (by omega)
    omega

private lemma cap_real (p : ℕ) [Fact p.Prime] {X β γ : ℝ}
    (hX : 1 ≤ X) (hβ : 0 < β) (hγβ : γ ≤ β) :
    (capB p ⌈X^β⌉₊ ⌊X^γ⌋₊ : ℝ) ≤ 4 * (p:ℝ) * X^β := by
  have hX' : 0 < X := by linarith
  have hY := Real.one_le_rpow hX hβ.le
  have hL := Nat.ceil_lt_add_one (show 0 ≤ X^β by positivity)
  have hD := (Nat.floor_le (show 0 ≤ X^γ by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hX hγβ)
  have hc : (capB p ⌈X^β⌉₊ ⌊X^γ⌋₊ : ℝ) ≤ (p:ℝ) * (⌈X^β⌉₊ + (⌊X^γ⌋₊:ℝ) + 1) := by
    exact_mod_cast cap_bound p ⌈X^β⌉₊ ⌊X^γ⌋₊
  refine hc.trans ?_
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma cap_lower (p L D : ℕ) [Fact p.Prime] : L ≤ capB p L D := by
  have h := Nat.find_spec
    (⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩ : ∃ k, L + D < p ^ k)
  exact (Nat.le_add_right L D).trans h.le

private lemma eventually_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, log X ≤ X^δ := by
  filter_upwards [(isLittleO_log_rpow_atTop hδ).bound (c := 1) one_pos,
    eventually_gt_atTop (0:ℝ)] with X h hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (Real.rpow_pos_of_pos hX δ)] at h
  exact (le_abs_self _).trans h

private lemma compare_power {X α : ℝ} (hX : 0 < X) (k : ℕ) :
    X ^ (1/2 - (k:ℝ) * α) ≤ 2 * (√(X/2) * (X ^ (-α))^k) := by
  have hx : √X ≤ 2 * √(X/2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have he : X ^ (1/2 - (k:ℝ) * α) = √X * (X ^ (-α))^k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

private lemma cap_scale (p : ℕ) [Fact p.Prime] {X γ α β δ : ℝ} (hX : 1 ≤ X)
    (hγ : 0 < γ) (h1 : γ < α) (h2 : α + γ < β)
    (hδ : δ = (1/2 - 2*α - β) / 4) (hy : 8 * (p:ℝ) ≤ X^δ) :
    let B := capB p ⌈X^β⌉₊ ⌊X^γ⌋₊
    1 ≤ (B:ℝ) * X^(-α) ∧
      (B:ℝ) * (X^δ)^3 ≤ √(X/2) * (X^(-α))^2 := by
  intro B
  have hX₀ : 0 < X := by linarith
  have hB : X^β ≤ (B:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (cap_lower p ⌈X^β⌉₊ ⌊X^γ⌋₊))
  have hB' : (B:ℝ) ≤ 4 * (p:ℝ) * X^β :=
    cap_real p hX (by linarith) (by linarith)
  constructor
  · calc
      1 ≤ X ^ (β + -α) := Real.one_le_rpow hX (by linarith)
      _ = X^β * X^(-α) := Real.rpow_add hX₀ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  · have he : X^β * (X^δ)^4 = X ^ (1/2 - 2 * α) := by
      rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
      congr 1
      norm_num
      linarith
    have hp : X ^ (1/2 - 2 * α) ≤ 2 * (√(X/2) * (X ^ (-α))^2) := by
      simpa using (compare_power (α := α) hX₀ 2)
    calc
      _ ≤ 4 * (p:ℝ) * X^β * (X^δ)^3 := mul_le_mul_of_nonneg_right hB' (by positivity)
      _ ≤ (X^δ / 2) * X^β * (X^δ)^3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = X ^ (1/2 - 2 * α) / 2 := by rw [← he]; ring
      _ ≤ _ := by linarith only [hp]

end PrimeTilt

open PrimeTilt in
/-- The stronger cap range follows from the explicit estimate with c = 1/64. -/
theorem plancherelPrime_of_explicit (H : PlancherelPrimeExplicit) : PlancherelPrime := by
  intro p _ γ α β hγ h1 h2 h3
  obtain ⟨N₀, hN₀⟩ := H
  let δ := (1/2 - 2*α - β) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have hα : 0 < α := hγ.trans h1
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hτlim : ∀ᶠ X : ℝ in atTop, X ^ (-α) < 1/5 :=
    (tendsto_rpow_neg_atTop hα).eventually (gt_mem_nhds (by norm_num))
  have hy := tendsto_rpow_atTop hδ
  refine ⟨1/64, by norm_num, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, hcast.eventually (eventually_ge_atTop (1:ℝ)),
    hcast.eventually (eventually_ge_atTop (2 * (exp 1)^2)),
    hcast.eventually hτlim, hcast.eventually (hy.eventually_ge_atTop 100000),
    hcast.eventually (hy.eventually_ge_atTop (8*(p:ℝ))),
    hcast.eventually (eventually_log hδ)] with N hN hX hXT hτ' hy₁ hy₂ hlog
  let X := (N:ℝ)
  let T := √(X / 2)
  let τ := X ^ (-α)
  let B := capB p ⌈X^β⌉₊ ⌊X^γ⌋₊
  have hX₀ : 0 < X := by unfold X; linarith
  have hTexp : exp 1 ≤ T := by
    have h : (exp 1)^2 ≤ X / 2 := by unfold X; linarith
    exact (Real.le_sqrt (Real.exp_pos _).le (by positivity)).mpr h
  have hT : 1 ≤ T := (Real.one_le_exp (by norm_num)).trans hTexp
  have hT₀ : 0 < T := by linarith
  have hl : 1 ≤ log T := by
    have h := Real.log_le_log (Real.exp_pos _) hTexp
    rwa [Real.log_exp] at h
  have hTX : T ≤ X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hX₀.le, ?_⟩
    unfold X
    nlinarith
  have hly : log T ≤ X^δ := (Real.log_le_log hT₀ hTX).trans hlog
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hBr : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hτ : 0 < τ := Real.rpow_pos_of_pos hX₀ _
  have hs : ((2 * (B - 1) : ℕ) : ℝ) ≤ 2 * (B:ℝ) := by
    exact_mod_cast (show 2 * (B - 1) ≤ 2 * B by omega)
  obtain ⟨hb, hc⟩ := cap_scale p hX hγ h1 h2 (show δ = _ from rfl) hy₂
  obtain ⟨hH1, hH2, hfac⟩ := absorb hT hBr hτ hτ'.le hs hy₁ hl hly hb hc
  obtain ⟨n, hn₁, hn₂, hm⟩ := hN₀ N hN B (2 * (B - 1)) τ hB hτ hτ'.le hH1 hH2
  have hp : X ^ (1/2 - 3 * α) ≤ 2 * (T * τ^3) := by
    simpa [T, τ] using (compare_power (α := α) hX₀ 3)
  have hf : factor T B (2 * (B - 1) : ℕ) τ ≤ exp (-(1/64) * X^(1/2 - 3*α)) :=
    hfac.trans (Real.exp_le_exp.mpr (by linarith only [hp]))
  refine ⟨n, hn₁, hn₂, hm.trans (mul_le_mul_of_nonneg_right hf ?_)⟩
  exact Finset.sum_nonneg fun j _ => by positivity

-- Legacy alternate theorem omitted from the endpoint-specific independent port.








end TheoremP
