module

public import TheoremP.PrimePairs
public import TheoremP.PrimeGrowth
public import TheoremP.PrimeGap
public import TheoremP.PrimeSimpleFactor

@[expose] public section

/-!
# An elementary finite-size proof of the explicit Plancherel′ estimate

Take n = floor(3N/4). The original and shifted square moments are taken at
levels n and n+B. The lower bound uses the positive first-row commutator.
The only large-shift penalty beyond terms linear in B is 2B²/(τT).
-/

noncomputable section
open Classical Finset Real
namespace TheoremP.Tilt.Prime
open TheoremP.PrimeTilt

private lemma combine {A C F G X Y Z M g p u l : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hF : 0 ≤ F) (hu : 0 ≤ u)
    (hX : X ≤ C * exp g * F) (hY : Y ≤ C * exp g * G)
    (hG : G ≤ A^2 * exp u * F)
    (hZ : 2 * A * Z ≤ exp p * (A^2 * X + Y))
    (hM : A * exp (-l) * F ≤ M) :
    Z ≤ C * exp (g + p + u + l) * M := by
  have hinc : F ≤ exp u * F :=
    le_mul_of_one_le_left hF (Real.one_le_exp_iff.mpr hu)
  have hx : A^2 * X ≤ A^2 * (C * exp g * (exp u * F)) :=
    mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left hinc
      (by positivity))) (sq_nonneg _)
  have hy : Y ≤ C * exp g * (A^2 * exp u * F) :=
    hY.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have he : exp g * exp p * exp u = exp (g+p+u+l) * exp (-l) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  refine hZ.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (exp_pos _).le).trans ?_)
  calc
    _ = 2 * A * (C * (exp g * exp p * exp u) * (A * F)) := by ring
    _ = 2 * A * (C * exp (g+p+u+l) * (A * exp (-l) * F)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM
      (by positivity)) (by positivity)

/-- A uniform estimate at any suitable fixed level. The shift and gap can
be arbitrary natural numbers. -/
theorem explicit_fixed {n : ℕ} {T τ : ℝ} (hT : 2 ≤ T) (hτ : 0 < τ) (hτ' : τ ≤ 1/5)
    (hscale : 10/9*T ≤ √(n:ℝ)) (hlog : 20 * log T ≤ T*τ^3) (B s₀ : ℕ) :
    ∑ j ∈ range (n+1), exp (-τ*j) * ((h n B j : ℝ) - hGood n B s₀ j) ≤
      simpleFactor T B s₀ τ * ∑ j ∈ range (n+1), exp (-τ*j) * (h n B j : ℝ) := by
  let R := n+B+1
  have hnR : n+B ≤ R := Nat.le_succ _
  have hn : n ≤ R := by omega
  have hR : 1 ≤ R := by omega
  have hT0 : 0 < T := by linarith
  have hroot : T ≤ √(n:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := Real.sqrt_pos.mp (by linarith)
  have hq := Real.one_lt_exp_iff.mpr hτ
  obtain ⟨s,hs,hs',hsq,hscale',hpair⟩ := Sharp.parameters hT hτ hτ' hscale hlog
  have heq : s^2 = (exp τ-1)^2 / exp τ := by
    rw [hsq, div_pow, exp_cast_sq]
  have hnτ : τ*T ≤ (n:ℝ) := by
    refine hscale'.trans ?_
    calc
      _ ≤ √(n:ℝ) * √(n:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hn0.le
  have hg := first_growth hnR hT hroot hnτ hτ hq hs hs' heq
  have hm := mixed_lower hn hn0 hT0 hτ hs hs' hsq hscale' B
  have hz := exceptional_pairs hR hτ n B s₀ ((√(n:ℝ))^B)
  have hcomparison := combine (by positivity : 0 < (√(n:ℝ))^B)
    (by positivity : 0 ≤ 36*T) (first_nonneg R n hq)
    (by positivity : 0 ≤ (B:ℝ)^2/(τ*T) + 2*B/T)
    (hpair R n le_rfl hn) (hpair R (n+B) (by omega) hnR) hg hz hm
  have he : -(T * τ^3) / 16 + τ * s₀ / 2 +
      ((B:ℝ)^2 / (τ*T) + 2*B/T) + (τ*B/2 + (B:ℝ)^2 / (τ*T)) =
      -(T * τ^3) / 16 + τ * s₀ / 2 + 2 * (B:ℝ)^2 / (τ*T) + τ*B/2 + 2*B/T := by ring
  rw [he] at hcomparison
  rw [← exceptional_total hn B s₀ τ, ← mixed_total hn B τ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hcomparison (exp_pos _).le

end TheoremP.Tilt.Prime

namespace TheoremP
open TheoremP.PrimeTilt TheoremP.Tilt.Prime

/-- Plancherel′ with the constants of the written statement. The elementary
estimate holds without the additional shift restriction (H2). -/
theorem plancherelPrimeExplicit_proof : PlancherelPrimeExplicit := by
  refine ⟨12, ?_⟩
  intro N hN B s₀ τ T hB hτ hτ' hlog _hshift
  let n := 3*N/4
  have hN' : 12 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 2 * (N:ℝ) ≤ 3 * (n:ℝ) := by
    exact_mod_cast (show 2*N ≤ 3*n by unfold n; omega)
  have hT2 : T^2 = (N:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT : 2 ≤ T := by nlinarith
  have hscale : 10/9*T ≤ √(n:ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity), Real.sqrt_nonneg (n:ℝ)]
  refine ⟨n, by unfold n; omega, by unfold n; omega, ?_⟩
  refine le_trans (explicit_fixed hT hτ hτ' hscale hlog B s₀) ?_
  exact mul_le_mul_of_nonneg_right
    (simpleFactor_le (by linarith : 1 ≤ T) (by exact_mod_cast hB : 1 ≤ (B:ℝ)) hτ)
    (sum_nonneg fun _ _ => by positivity)

end TheoremP
