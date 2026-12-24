module

public import TheoremP.SamplingAt

@[expose] public section

/-!
# The sampling bounds sharpened to `1/64` per piece (lead's ruling, option (a))

`heavy_numeric64`, `heavy_degree_numeric64`, `four_numeric64`: the numerical bounds of the
first, second and fourth sampling properties (MixedSwitching l. 21, 22, 24) at `1/64` each in
place of `1/16`, `1/16`, `1/8` (same hypotheses; the true values are far smaller).
`sample_bad_at64`: `Pr[SampleBad] ≤ 7/64` (was `15/32`); `sample_bad_both64`: with the column
sides of properties 1 and 2 (MS l. 21: "on both sides combined"), `Pr[SampleBad ∨ ColBad] ≤
9/64` (was `19/32`).  So the good event has probability `≥ 55/64 ≥ 1/2`, as `hLy` needs.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light.Classes
open TheoremP.Light Finset Real Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

theorem heavy_numeric64 {r t c : ℕ} (ht : t = 6*(r+1)) (hc : c ≤ 2^r) :
    (c:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/64 := by
  have ht0 : (0:ℝ) < t := by rw [ht]; positivity
  have e1 : exp 1*(t:ℝ)/(50*t) = exp 1/50 := by field_simp
  have h2 : exp 1/50 ≤ 1/2 := by linarith [exp_one_lt_three]
  have h3 : (exp 1/50)^(50*(t:ℝ)) ≤ (1/2:ℝ)^(50*(t:ℝ)) :=
    rpow_le_rpow (by positivity) h2 (by positivity)
  have h4 : (1/2:ℝ)^(50*(t:ℝ)) = (1/2:ℝ)^(50*t) := by
    rw [← rpow_natCast]; push_cast; rfl
  have h5 : (1/2:ℝ)^(50*t) ≤ (1/2:ℝ)^(r+6) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc' : (c:ℝ) ≤ 2^r := by exact_mod_cast hc
  rw [e1]
  calc (c:ℝ) * (exp 1/50)^(50*(t:ℝ)) ≤ 2^r * (1/2:ℝ)^(r+6) :=
        mul_le_mul hc' (h3.trans (h4.le.trans h5)) (by positivity) (by positivity)
    _ = 1/64 := by
        rw [pow_add, one_div, inv_pow, inv_pow]
        field_simp
        norm_num

set_option exponentiation.threshold 600 in
theorem heavy_degree_numeric64 {r t n K c Xc : ℕ} (ht : t = 6*(r+1)) (hn : 2^269*t^2 ≤ n)
    (hc : c ≤ 2^r) (hX : Xc ≤ 3*K*t*n) (hK : K ≤ 2^300) :
    (c:ℝ) * (Xc * (exp 1/4)^((n:ℝ)/(2^49*t))) ≤ 1/64 := by
  have ht1 : 1 ≤ t := by omega
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht1
  have hnr : (2:ℝ)^269*t^2 ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hnr
  set w : ℝ := (n:ℝ)/(3*2^52*t) with hw
  have hw0 : 0 < w := by positivity
  -- w ≥ 2^215 t
  have hwt : (2:ℝ)^215*t ≤ w := by
    rw [hw, le_div_iff₀ (by positivity)]
    have : (2:ℝ)^215*t*(3*2^52*t) = 3*2^267*t^2 := by ring
    rw [this]
    have h3 : (3:ℝ)*2^267 ≤ 2^269 := by norm_num
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans hnr
  -- the base
  have hbase : exp 1/4 ≤ exp (-(1/4:ℝ)) := by
    have h1 := (exp_bound_div_one_sub_of_interval' (x := 1/4) (by norm_num) (by norm_num)).le
    have h2 : exp (1/4:ℝ) ≤ 4/3 := by norm_num at h1 ⊢; linarith
    have h3 : (3/4:ℝ) ≤ exp (-(1/4:ℝ)) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      norm_num; linarith
    linarith [exp_one_lt_three]
  have hy0 : (0:ℝ) ≤ (n:ℝ)/(2^49*t) := by positivity
  have hpow : (exp 1/4)^((n:ℝ)/(2^49*t)) ≤ exp (-(6*w)) := by
    refine (rpow_le_rpow (by positivity) hbase hy0).trans (le_of_eq ?_)
    rw [← exp_mul]
    congr 1
    rw [hw]; field_simp; ring
  -- the terms
  have hcle : (c:ℝ) ≤ exp w := by
    have h1 : (c:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hc
    have h2 : (2:ℝ)^r ≤ exp (r:ℝ) := by
      rw [← exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
    have h3 : (r:ℝ) ≤ w := by
      have : (r:ℝ) ≤ t := by rw [ht]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
      have h215 : (t:ℝ) ≤ (2:ℝ)^215*t := by nlinarith [show (1:ℝ) ≤ 2^215 by norm_num]
      linarith
    exact h1.trans (h2.trans (exp_le_exp.mpr h3))
  -- the rows
  have hXle : 16*(Xc:ℝ) ≤ exp (3*w) := by
    have he : w ≤ exp w := by linarith [add_one_le_exp w]
    have h3 : exp (3*w) = exp w * exp w * exp w := by rw [← exp_add, ← exp_add]; congr 1; ring
    have hcube : w * ((2:ℝ)^215*t) * ((2:ℝ)^215*t) ≤ exp w * exp w * exp w := by
      have a1 : (2:ℝ)^215*t ≤ exp w := hwt.trans he
      exact mul_le_mul (mul_le_mul he a1 (by positivity) (exp_pos _).le) a1 (by positivity)
        (by positivity)
    have hXr : (Xc:ℝ) ≤ 3*K*t*n := by exact_mod_cast hX
    have hKr : (K:ℝ) ≤ 2^300 := by exact_mod_cast hK
    have hval : w * ((2:ℝ)^215*t) * ((2:ℝ)^215*t) = (n:ℝ)*t*(2^378/3) := by
      rw [hw]; field_simp
    rw [h3]
    refine le_trans ?_ hcube
    rw [hval]
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have : 16*(3*(K:ℝ)*t*n) ≤ (n:ℝ)*t*(2^378/3) := by
      have h48 : 48*(K:ℝ) ≤ 2^378/3 := by
        have : (48:ℝ)*2^300 ≤ 2^378/3 := by norm_num
        linarith
      have hnt : (0:ℝ) ≤ (n:ℝ)*t := by positivity
      nlinarith
    linarith
  have hsplit : exp (-(6*w)) = exp (-w) * exp (-(3*w)) * exp (-(2*w)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have i1 : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  have i3 : exp (-(3*w)) * exp (3*w) = 1 := by rw [← exp_add]; simp
  have hle1 : exp (-(2*w)) ≤ 1/4 := by
    have h1 : 1 + 2*w ≤ exp (2*w) := by linarith [add_one_le_exp (2*w)]
    have h2 : (4:ℝ) ≤ 1 + 2*w := by
      have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht1
      have t2 : (t:ℝ) ≤ 2^215*t := le_mul_of_one_le_left (by linarith) (by norm_num)
      linarith
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have hX0 : (0:ℝ) ≤ Xc := Nat.cast_nonneg _
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  calc (c:ℝ) * (Xc * (exp 1/4)^((n:ℝ)/(2^49*t)))
      ≤ exp w * ((exp (3*w)/16) * exp (-(6*w))) := by
        refine mul_le_mul hcle ?_ (by positivity) (exp_pos _).le
        exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
    _ = (exp (-w) * exp w) * (exp (-(3*w)) * exp (3*w)) * exp (-(2*w)) / 16 := by
        rw [hsplit]; ring
    _ ≤ 1/64 := by rw [i1, i3]; linarith


set_option exponentiation.threshold 600 in
theorem four_numeric64 {r t k n K P Uc : ℕ} (ht : t = 6*(r+1)) (hk : k = 2^20*t)
    (hn : 2^269*t^2 ≤ n) (hP : P ≤ 3*K*t*n) (hK : 2^40*K*t ≤ n)
    (hU : Uc ≤ (2^r+1)^(k+1)) :
    (P:ℝ) * (Uc * (2 * exp (-(n:ℝ)/2^15))) ≤ 1/64 := by
  set x : ℝ := (n:ℝ)/2^16 with hx
  have hx0 : 0 ≤ x := by positivity
  have hsplit : exp (-(n:ℝ)/2^15) = exp (-x) * exp (-x) := by
    rw [← exp_add]; congr 1; rw [hx]; ring
  -- the unions
  have hUle : 8*(Uc:ℝ) ≤ exp x := by
    have h1 : (Uc:ℝ) ≤ ((2:ℝ)^(r+1))^(k+1) := by
      have : (2^r+1)^(k+1) ≤ (2^(r+1))^(k+1) :=
        Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega) _
      exact_mod_cast hU.trans this
    have h2 : ((2:ℝ)^(r+1))^(k+1) ≤ exp (((r+1)*(k+1) : ℕ) : ℝ) := by
      rw [← pow_mul, ← exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
    have h3 : (((r+1)*(k+1) : ℕ) : ℝ) + 3 ≤ x := by
      rw [hx, le_div_iff₀ (by positivity)]
      have : ((r+1)*(k+1)+3)*2^16 ≤ n := by
        have h4 : (r+1)*(k+1) ≤ t*(2^21*t) := by
          refine Nat.mul_le_mul (by omega) ?_
          rw [hk]; have : 1 ≤ t := by omega
          nlinarith
        have ht1 : 1 ≤ t := by omega
        calc ((r+1)*(k+1)+3)*2^16 ≤ (t*(2^21*t)+3*(t*t))*2^16 :=
              Nat.mul_le_mul_right _ (Nat.add_le_add h4 (by nlinarith))
          _ = (2^37+3*2^16)*t^2 := by ring
          _ ≤ 2^269*t^2 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ n := hn
      exact_mod_cast this
    have h2e : (8:ℝ) ≤ exp 3 := by
      have : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      have h3 : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
      rw [h3]; nlinarith
    calc 8*(Uc:ℝ) ≤ exp 3 * exp (((r+1)*(k+1) : ℕ) : ℝ) :=
          mul_le_mul h2e (h1.trans h2) (by positivity) (exp_pos _).le
      _ = exp ((((r+1)*(k+1) : ℕ) : ℝ) + 3) := by rw [← exp_add]; ring_nf
      _ ≤ exp x := exp_le_exp.mpr h3
  -- the vertices
  have hPle : 16*(P:ℝ) ≤ exp x := by
    have hq := quadratic_le_exp_of_nonneg hx0
    have h1 : 16*(P:ℝ) ≤ x^2/2 := by
      have hPn : ((P:ℕ):ℝ) ≤ 3*K*t*n := by exact_mod_cast hP
      have hKn : (2:ℝ)^40*K*t ≤ n := by exact_mod_cast hK
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [hx, div_pow, div_div, le_div_iff₀ (by positivity)]
      have : 16*(3*(K:ℝ)*t*n)*((2^16)^2*2) ≤ (n:ℝ)^2 := by
        have : 16*(3*(K:ℝ)*t)*((2^16)^2*2) ≤ (2:ℝ)^40*K*t := by
          have hKt : (0:ℝ) ≤ (K:ℝ)*t := by positivity
          nlinarith
        nlinarith
      nlinarith
    nlinarith
  have hP0 : (0:ℝ) ≤ P := Nat.cast_nonneg P
  have he : 0 < exp x := exp_pos x
  rw [hsplit]
  have hinv : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hm : (0:ℝ) ≤ exp (-x) := (exp_pos _).le
  calc (P:ℝ) * (Uc * (2 * (exp (-x) * exp (-x))))
      ≤ (exp x/16) * ((exp x/8) * (2 * (exp (-x) * exp (-x)))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (exp (-x) * exp x)^2/64 := by ring
    _ = 1/64 := by rw [hinv]; norm_num


set_option exponentiation.threshold 600 in
theorem sample_bad_at64 (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {r t n M K a k : ℕ}
    (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hn : 2^269*t^2 ≤ n) (hM : M = K*t*n)
    (hK : 2^64 ≤ K) (hK' : K ≤ 2^300) (hKn : 2^40*K*t ≤ n)
    (hY : Y.card = M) (hXl : M ≤ X.card) (hXu : X.card ≤ 3*K*t*n)
    (han : n ≤ a) (ha2 : a ≤ 2*n)
    (hJ : ∀ i ∈ I, (J i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hL : ∀ i ∈ I, (L i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hrow : ∀ i ∈ I, ∀ x ∈ X, ((nbr (L i) x Y).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hcol : ∀ i ∈ I, ∀ y ∈ Y, ((nbc (L i) y X).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hk : k = 2^20*t) (hU : 𝒰.card ≤ (2^r+1)^(k+1)) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n)
      (SampleBad I J L 𝒰 X Y ((M:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) a n) ≤ 7/64 := by
  have ht1 : 1 ≤ t := by omega
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2^269*t^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_two_pow) hK
  have hM1 : 1 ≤ M := by
    rw [hM]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have tR : (0:ℝ) < t := by exact_mod_cast ht1
  have nR : (0:ℝ) < n := by exact_mod_cast hn1
  have KR : (0:ℝ) < K := by exact_mod_cast hK1
  have MR : (0:ℝ) < M := by exact_mod_cast hM1
  have hMR : (M:ℝ) = K*t*n := by exact_mod_cast hM
  have hKR : (2:ℝ)^64 ≤ K := by exact_mod_cast hK
  have XR : (M:ℝ) ≤ X.card := by exact_mod_cast hXl
  have XR0 : (0:ℝ) < X.card := lt_of_lt_of_le MR XR
  have aR : (a:ℝ) ≤ 2*n := by exact_mod_cast ha2
  have hYR : (Y.card:ℝ) = M := by exact_mod_cast hY
  have haX : a ≤ X.card := by
    have : 2*n ≤ M := by
      rw [hM]
      calc 2*n ≤ 2^64*1*n := by omega
        _ ≤ K*t*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul hK ht1)
    omega
  have hnY : n ≤ Y.card := by
    rw [hY, hM]
    calc n = 1*1*n := by ring
      _ ≤ K*t*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul hK1 ht1)
  -- the sampling rate on rows
  have rate : (a:ℝ)/X.card ≤ 2*n/M := by
    rw [div_le_div_iff₀ XR0 MR]
    nlinarith
  have rate0 : (0:ℝ) ≤ (a:ℝ)/X.card := by positivity
  refine (sample_bad_prob I J L 𝒰 X Y haX hnY (by omega) (θ := (M:ℝ)/(2^51*t)) (u := 50*t)
    (ν := t) (A := (M:ℝ)/(2^50*t)) (ν₁ := 8192*t*n) (u₁ := (M:ℝ)/2^16)
    (ν₂ := (n:ℝ)/(2^49*t)) (ν₃ := (n:ℝ)/2^16) (u₃ := (n:ℝ)/2^14) (by positivity)
    (fun i hi => heavy_mean (J i) X Y ht1 hn1 hM hK (hJ i hi) hXl ha2) tR (by linarith)
    (by positivity) hrow ?_ (by positivity) ?_ ?_ (by positivity) ?_ (by positivity) ?_).trans ?_
  · -- mean of the row-degree sum
    intro i hi
    have h1 : ((L i ∩ X ×ˢ Y).card : ℝ) ≤ 4096*t*M := by exact_mod_cast hL i hi
    calc ((a:ℝ)/X.card) * (L i ∩ X ×ˢ Y).card ≤ (2*n/M) * (4096*t*M) :=
          mul_le_mul rate h1 (by positivity) (by positivity)
      _ = 8192*t*n := by field_simp; norm_num
  · -- ν₁ ≤ u₁
    rw [hMR, le_div_iff₀ (by positivity)]
    have : (8192:ℝ)*2^16 ≤ K := le_trans (by norm_num) hKR
    nlinarith [mul_pos tR nR]
  · -- column degrees into the sampled rows
    intro i hi y hy
    calc ((a:ℝ)/X.card) * (nbc (L i) y X).card ≤ (2*n/M) * ((M:ℝ)/(2^50*t)) :=
          mul_le_mul rate (hcol i hi y hy) (by positivity) (by positivity)
      _ = (n:ℝ)/(2^49*t) := by field_simp
  · rw [hYR]
    exact le_of_eq (by field_simp)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · -- the total is below one
    have e1 : (I.card:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/64 := heavy_numeric64 ht hI
    have e2 : (I.card:ℝ) * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * ((M:ℝ)/(2^51*t))))) ≤
        1/64 := by
      have : 4*(((n:ℝ)/Y.card) * ((M:ℝ)/(2^51*t))) = (n:ℝ)/(2^49*t) := by
        rw [hYR]; field_simp; ring
      rw [this]
      exact heavy_degree_numeric64 ht hn hI hXu hK'
    have hq : exp 1/4 ≤ 3/4 := by have := exp_one_le_three; linarith
    have hx : 4*((r:ℝ)+6) ≤ 2^33*(t:ℝ) := by
      have : (t:ℝ) = 6*((r:ℝ)+1) := by rw [ht]; push_cast; ring
      rw [this]
      have : (0:ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have e3 : (I.card:ℝ) * (exp 1*(8192*t*n)/((M:ℝ)/2^16))^(((M:ℝ)/2^16)/((M:ℝ)/(2^50*t))) ≤
        1/64 := by
      refine small_tail hI (by positivity) ?_ ?_
      · have : exp 1*(8192*t*n)/((M:ℝ)/2^16) = exp 1 * 2^29 / K := by
          rw [hMR]; field_simp; ring
        rw [this, div_le_iff₀ KR]
        have := exp_one_le_three
        have : exp 1 * 2^29 ≤ 3*2^29 := by nlinarith
        nlinarith
      · have : ((M:ℝ)/2^16)/((M:ℝ)/(2^50*t)) = 2^34*(t:ℝ) := by field_simp
        rw [this]
        nlinarith
    have e4 : (I.card:ℝ) * (Y.card * (exp 1/4)^(4*((n:ℝ)/(2^49*t)))) ≤ 1/64 := by
      have hpow : (exp 1/4)^(4*((n:ℝ)/(2^49*t))) ≤ (exp 1/4)^((n:ℝ)/(2^49*t)) :=
        rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by
          have : (0:ℝ) ≤ (n:ℝ)/(2^49*t) := by positivity
          linarith)
      have hYc : Y.card ≤ 3*K*t*n := by rw [hY, hM, show 3*K*t*n = 3*(K*t*n) by ring]; omega
      refine le_trans ?_ (heavy_degree_numeric64 (Xc := Y.card) ht hn hI hYc hK')
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)
    have e5 : (I.card:ℝ) * (exp 1*((n:ℝ)/2^16)/((n:ℝ)/2^14))^(((n:ℝ)/2^14)/(4*((n:ℝ)/(2^49*t))))
        ≤ 1/64 := by
      refine small_tail hI (by positivity) ?_ ?_
      · have : exp 1*((n:ℝ)/2^16)/((n:ℝ)/2^14) = exp 1/4 := by field_simp; ring
        rw [this]; exact hq
      · have : ((n:ℝ)/2^14)/(4*((n:ℝ)/(2^49*t))) = 2^33*(t:ℝ) := by field_simp; ring
        rw [this]; exact hx
    have hexp : exp (-(a:ℝ)/2^15) ≤ exp (-(n:ℝ)/2^15) := by
      apply exp_le_exp.mpr
      have : (n:ℝ) ≤ a := by exact_mod_cast han
      have h2 : (0:ℝ) < 2^15 := by positivity
      rw [div_le_div_iff_of_pos_right h2]
      linarith
    have hYc : Y.card ≤ 3*K*t*n := by rw [hY, hM, show 3*K*t*n = 3*(K*t*n) by ring]; omega
    have e6 : (Y.card:ℝ) * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) ≤ 1/64 := by
      refine le_trans ?_ (four_numeric64 ht hk hn hYc hKn hU)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)) (by positivity)
    have e7 : (X.card:ℝ) * (𝒰.card * (2 * exp (-(n:ℝ)/2^15))) ≤ 1/64 :=
      four_numeric64 ht hk hn hXu hKn hU
    have hsplit : (I.card:ℝ) * (((exp 1*(8192*t*n)/((M:ℝ)/2^16))^(((M:ℝ)/2^16)/((M:ℝ)/(2^50*t)))
        + Y.card * (exp 1/4)^(4*((n:ℝ)/(2^49*t)))) +
        (exp 1*((n:ℝ)/2^16)/((n:ℝ)/2^14))^(((n:ℝ)/2^14)/(4*((n:ℝ)/(2^49*t))))) ≤
        1/64 + 1/64 + 1/64 := by
      have := add_le_add (add_le_add e3 e4) e5
      refine le_trans (le_of_eq ?_) this
      ring
    linarith


set_option exponentiation.threshold 600 in
/-- **Rows and columns: the bad event has probability at most `9/64`.** -/
theorem sample_bad_both64 (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {r t n M K a k : ℕ}
    (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hn : 2^269*t^2 ≤ n) (hM : M = K*t*n)
    (hK : 2^64 ≤ K) (hK' : K ≤ 2^300) (hKn : 2^40*K*t ≤ n)
    (hY : Y.card = M) (hXl : M ≤ X.card) (hXu : X.card ≤ 3*K*t*n)
    (han : n ≤ a) (ha2 : a ≤ 2*n) (hrate : n * X.card ≤ a * M)
    (hJ : ∀ i ∈ I, (J i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hL : ∀ i ∈ I, (L i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hrow : ∀ i ∈ I, ∀ x ∈ X, ((nbr (L i) x Y).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hcol : ∀ i ∈ I, ∀ y ∈ Y, ((nbc (L i) y X).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hk : k = 2^20*t) (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    (haX : a ≤ X.card) (hnY : n ≤ Y.card) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n)
      (fun q => SampleBad I J L 𝒰 X Y ((M:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) a n q ∨
        ColBad I J X Y ((M:ℝ)/(2^51*t)) (50*t) a q) ≤ 9/64 := by
  have ht1 : 1 ≤ t := by omega
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2^269*t^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hK1 : 1 ≤ K := le_trans (Nat.one_le_two_pow) hK
  have hM1 : 1 ≤ M := by
    rw [hM]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have tR : (0:ℝ) < t := by exact_mod_cast ht1
  have nR : (0:ℝ) < n := by exact_mod_cast hn1
  have MR : (0:ℝ) < M := by exact_mod_cast hM1
  have XR0 : (0:ℝ) < X.card := lt_of_lt_of_le MR (by exact_mod_cast hXl)
  have hYc : Y.card ≤ 3*K*t*n := by rw [hY, hM, show 3*K*t*n = 3*(K*t*n) by ring]; omega
  have hmean : ∀ i ∈ I, ((n:ℝ)/Y.card) * (heavyCol (J i) X Y ((M:ℝ)/(2^51*t))).card ≤ t :=
    fun i hi => heavy_mean (tr (J i)) Y X ht1 hn1 hM hK
      (by rw [tr_inter_card]; exact hJ i hi) (le_of_eq hY.symm) (by omega)
  have e1 : (I.card:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/64 := heavy_numeric64 ht hI
  have e2 : (I.card:ℝ) * (Y.card * (exp 1/4)^(4*(((a:ℝ)/X.card) * ((M:ℝ)/(2^51*t))))) ≤
      1/64 := by
    have hexp : (n:ℝ)/(2^49*t) ≤ 4*(((a:ℝ)/X.card) * ((M:ℝ)/(2^51*t))) := by
      have hr : (n:ℝ)/M ≤ (a:ℝ)/X.card := by
        rw [div_le_div_iff₀ MR XR0]
        exact_mod_cast hrate
      have : 4*(((n:ℝ)/M) * ((M:ℝ)/(2^51*t))) = (n:ℝ)/(2^49*t) := by field_simp; norm_num
      rw [← this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity))
        (by norm_num)
    have hq : exp 1/4 ≤ 1 := by have := exp_one_le_three; linarith
    have hpow := rpow_le_rpow_of_exponent_ge (show (0:ℝ) < exp 1/4 by positivity) hq hexp
    refine le_trans ?_ (heavy_degree_numeric64 (Xc := Y.card) ht hn hI hYc hK')
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
      (by positivity)
  refine ((prob_or _ _ _).trans (add_le_add
    (sample_bad_at64 I J L 𝒰 X Y ht hI hn hM hK hK' hKn hY hXl hXu han ha2 hJ hL hrow hcol hk hU)
    (col_bad_prob I J X Y haX hnY (by omega) (θ := (M:ℝ)/(2^51*t)) (u := 50*t) (ν := t)
      (by positivity) hmean tR (by linarith)))).trans ?_
  linarith


end TheoremP.Light.Classes
