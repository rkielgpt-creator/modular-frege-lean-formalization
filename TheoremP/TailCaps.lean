module

public import TheoremP.TailChoice

@[expose] public section
/-! Retain the optimizer inequalities at every level of GradedParameters,
then use them for the simultaneous tail exclusion. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical Matching Real

/- The following local lemmas reproduce the private parameter estimates from
GradedParameters.lean so this module is independent of changes to that file. -/
private lemma prefactor {T b η X : ℝ} (hb : 16384 ≤ b) (hη : 1 ≤ η) (hηb : η ≤ b)
    (hT : T = 16384 * b * η^2) (hX : 65536 * log (2*b) ≤ X) :
    36 ≤ T ∧ 16*η ≤ T ∧ 16384 * log T ≤ X := by
  have hb₀ : 0 < b := by linarith
  have hη₀ : 0 < η := by linarith
  have hη₂ : η ≤ η^2 := by nlinarith
  have hle : 16384 * η ≤ T := by
    rw [hT]
    nlinarith only [hη₂, mul_le_mul_of_nonneg_right hb (sq_nonneg η),
      sq_nonneg η]
  have hT₀ : 0 < T := by linarith
  have hpow : T ≤ b^4 := by
    calc
      T = 16384 * b * η^2 := hT
      _ ≤ b * b * b^2 := by gcongr
      _ = b^4 := by ring
  have h1 := Real.log_le_log hT₀ hpow
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 := Real.log_le_log hb₀ (show b ≤ 2*b by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma exp_saving {T τ b η X s D : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hs : s ≤ 2*b) (hD : D ≤ b)
    (hT : T = 16384*b*η^2) (hτ : τ = 1/(8*η)) (hX : X = b/η)
    (hlarge : 16*η ≤ T) :
    T*τ^3 = 32*X ∧
    τ*D + (-(T*τ^3)/16 + τ*s/2 + 2*b^2/(τ*T) + τ*b/2 + 2*b/T) ≤ -X := by
  have hT₀ : 0 < T := by linarith
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  have hc : T*τ^3 = 32*X := by rw [hT, hτ, hX]; field_simp; ring
  have hq : 2*b^2/(τ*T) = X/1024 := by rw [hT, hτ, hX]; field_simp; ring
  have hl : τ*b = X/8 := by rw [hτ, hX]; ring
  have hu : 2*b/T ≤ X/8 := by
    rw [← hl, hτ]
    calc
      _ ≤ 2*b/(16*η) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlarge
      _ = _ := by ring
  have hX₀ : 0 < X := by rw [hX]; positivity
  refine ⟨hc, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hs hτ₀.le,
    mul_le_mul_of_nonneg_left hD hτ₀.le, hc, hq, hl, hu, hX₀]

private lemma total_saving {T τ b X s D n : ℝ} (hT : 36 ≤ T)
    (hn : n = 2*T^2) (hl : 16384 * log T ≤ X) (hX : 0 < X)
    (he : τ*D + (-(T*τ^3)/16 + τ*s/2 + 2*b^2/(τ*T) + τ*b/2 + 2*b/T) ≤ -X) :
    (n+1) * exp (τ*D) * PrimeTilt.simpleFactor T b s τ ≤ exp (-(X/32)) := by
  have hT₀ : 0 < T := by linarith
  have hn₀ : 0 < n+1 := by rw [hn]; positivity
  have hn₁ : n+1 ≤ T^3 := by
    nlinarith only [hn, mul_le_mul_of_nonneg_right hT (sq_nonneg T),
      show 1 ≤ T^2 by nlinarith]
  have h1 := Real.log_le_log hn₀ hn₁
  have h2 := Real.log_le_log (show 0 < 36*T by positivity)
    (show 36*T ≤ T^2 by nlinarith)
  rw [Real.log_pow] at h1 h2
  norm_num at h1 h2
  unfold PrimeTilt.simpleFactor
  rw [← Real.exp_log hn₀, ← Real.exp_log (show 0 < 36*T by positivity),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [he, h1, h2, hl, hX]

private lemma pair_saving {X Y : ℝ} (hy : 1 ≤ Y) (hX : 65536 ≤ X)
    (hlog : 65536 * log (2*Y) ≤ X) :
    2 * exp (-(X/32)) ≤ 1/(100000*Y^6) := by
  have hY : 0 < Y := by linarith
  have h₂ : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₃ := Real.log_le_log hY (show Y ≤ 2*Y by linarith)
  have h₄ : 200000*Y^6 ≤ exp (X/32) := by
    calc
      _ ≤ (2:ℝ)^18 * Y^6 := by gcongr; norm_num
      _ = exp (log (2^18) + log (Y^6)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2^18),
          Real.exp_log (by positivity : 0 < Y^6)]
      _ ≤ _ := by
        rw [Real.exp_le_exp, Real.log_pow, Real.log_pow]
        norm_num
        linarith only [h₂, h₃, hX, hlog]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [h₄]

private lemma finite_bounds {b D η S n : ℕ} (hη : 1 ≤ η) (hD : 16*η ≤ D)
    (hb : 65536*D ≤ b)
    (hlog : 65536*(η:ℝ)*log (2*(b:ℝ)) ≤ (b:ℝ))
    (hS : 65536*(η:ℝ)*log (2*((S:ℝ)+1)) ≤ (b:ℝ))
    (hn : n = 2 * (16384*b*η^2)^2) :
    let τ := 1/(8*(η:ℝ))
    let L := b/2
    ∃ ε : ℝ, 0 < τ ∧ 0 ≤ ε ∧ exp (τ*η) ≤ 6/5 ∧
      (∑ j ∈ range (n+1), exp (-τ*j) *
          ((h n b j : ℝ) - hGood n b (2*(b-1)) j) ≤
        ε * ∑ j ∈ range (n+1), exp (-τ*j) * (h n b j : ℝ)) ∧
      (n+1)*ε + exp (-τ*L) < 1 ∧
      exp (-τ*L) + (n+1)*exp (τ*D)*ε ≤ 1/(100000*((S:ℝ)+1)^6) := by
  intro τ L
  let T : ℝ := 16384 * (b:ℝ) * (η:ℝ)^2
  let X : ℝ := (b:ℝ) / η
  let ε : ℝ := PrimeTilt.simpleFactor T b (2*(b-1) : ℕ) τ
  have hη₁ : 1 ≤ (η:ℝ) := by exact_mod_cast hη
  have hη₀ : 0 < (η:ℝ) := by linarith
  have hb₁ : 16384 ≤ (b:ℝ) := by exact_mod_cast (show 16384 ≤ b by omega)
  have hb₀ : 0 < (b:ℝ) := by linarith
  have hηb : (η:ℝ) ≤ b := by exact_mod_cast (show η ≤ b by omega)
  have hX : 65536 ≤ X :=
    (le_div_iff₀ hη₀).mpr (by exact_mod_cast (show 65536*η ≤ b by omega))
  have hX₀ : 0 < X := by linarith
  have hXb : 65536 * log (2*(b:ℝ)) ≤ X := by
    apply (le_div_iff₀ hη₀).mpr
    linarith only [hlog]
  have hXS : 65536 * log (2*((S:ℝ)+1)) ≤ X := by
    apply (le_div_iff₀ hη₀).mpr
    linarith only [hS]
  obtain ⟨hT, hlarge, hTl⟩ := prefactor (T := T) hb₁ hη₁ hηb rfl hXb
  have hT₀ : 0 < T := by linarith
  have hn' : (n:ℝ) = 2*T^2 := by rw [hn]; unfold T; push_cast; rfl
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1/5 :=
    one_div_le_one_div_of_le (by norm_num) (show 5 ≤ 8*(η:ℝ) by linarith)
  have heta : exp (τ*η) ≤ 6/5 := by
    rw [show τ*η = 1/8 by unfold τ; field_simp]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hs : ((2*(b-1) : ℕ) : ℝ) ≤ 2*(b:ℝ) := by
    exact_mod_cast (show 2*(b-1) ≤ 2*b by omega)
  have hDb : (D:ℝ) ≤ b := by exact_mod_cast (show D ≤ b by omega)
  obtain ⟨hc, he⟩ :=
    exp_saving (τ := τ) (X := X) hb₀ hη₀ hs hDb rfl rfl rfl hlarge
  have hscale : 10/9*T ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hn', sq_nonneg T]
  have hpl := Tilt.Prime.explicit_fixed (by linarith : 2 ≤ T) hτ hτ'
    hscale (by linarith only [hTl, hc, hX₀]) b (2*(b-1))
  have hε : 0 ≤ ε := by unfold ε PrimeTilt.simpleFactor; positivity
  have h2 : ((n:ℝ)+1)*exp (τ*D)*ε ≤ exp (-(X/32)) :=
    total_saving hT hn' hTl hX₀ he
  have h1 : exp (-τ*L) ≤ exp (-(X/32)) := by
    have hl : (b:ℝ) ≤ 4*(L:ℝ) := by
      exact_mod_cast (show b ≤ 4*L by unfold L; omega)
    rw [Real.exp_le_exp]
    unfold τ X
    field_simp
    linarith
  have hd : exp (-τ*L) + ((n:ℝ)+1)*exp (τ*D)*ε ≤ 1/(100000*((S:ℝ)+1)^6) := by
    refine le_trans ?_ (pair_saving (by simp) hX hXS)
    linarith only [h1, h2]
  refine ⟨ε, hτ, hε, heta, hpl, ?_, hd⟩
  have h3 : 1/(100000*((S:ℝ)+1)^6) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hY := one_le_pow₀ (show 1 ≤ (S:ℝ)+1 by simp) (n := 6)
    linarith only [hY]
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.one_le_exp (show 0 ≤ τ*D by positivity))
      (show 0 ≤ (n:ℝ)+1 by positivity)) hε
  linarith only [h4, hd, h3]

theorem all_scales (p : ℕ) [Fact p.Prime] (a D η S : ℕ)
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((S:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ)) :
    let b := p^a
    let n := 2*(16384*b*η^2)^2
    ∃ K H κ : ℕ, K+D ≤ n ∧ 100000*(S+1)^6*κ ≤ H ∧
      (∀ {σ : Type} (E : System p σ (Alg (ZMod p) (n+b) n)),
      (∀ s, E.A s = A (ZMod p) (K+s)) →
      (∀ s, E.R s = R (ZMod p) (K+s)) → Control E D η H κ) ∧
      ∀ j ≤ D, (gap (A (ZMod p) (m:=n+b) (n:=n) (K+j))
        (R (ZMod p) (K+j)):ℝ) ≤ H * exp (j/(8*(η:ℝ))) := by
  intro b n
  have ha : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, pow_zero] at hB
    omega
  let τ := 1/(8*(η:ℝ))
  let L := b/2
  have hDL : D+L ≤ p^a - 1 := by unfold L b; omega
  have hs : D+L < 2*(p^a - 1) := by omega
  obtain ⟨ε, hτ, hε, heta, hpl, hsmall, hd⟩ :=
    finite_bounds (n := n) hη hD hB hlog hS rfl
  obtain ⟨K, hKD, hmax, hdim, -⟩ :=
    caps_finite citedInputs_holds p n a D L ha τ ε hτ hε hDL hs hpl hsmall
  let H := HH n b K
  have hH : 0 ≤ (H:ℝ) := by positivity
  have hupper (j : ℕ) (hj : j ≤ D) :
      (qDim p (n+b) n (K+j) (K+j):ℝ) ≤ exp (τ*j) * (H:ℝ) := by
    have hj' : K+j ≤ n := by omega
    have hq : qDim p (n+b) n (K+j) (K+j) ≤ HH n b (K+j) := by
      rw [qDim_eq_sum, HH]
      exact sum_le_sum fun i hi =>
        layer_upper p ha (Nat.le_of_lt_succ (mem_range.mp hi)) hj'
    have h := mul_le_mul_of_nonneg_left (hmax (K+j) hj') (exp_pos (τ*((K+j:ℕ):ℝ))).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show τ*((K+j:ℕ):ℝ) + -τ*((K+j:ℕ):ℝ) = 0 by ring,
      show τ*((K+j:ℕ):ℝ) + -τ*K = τ*j by push_cast; ring,Real.exp_zero, one_mul] at h
    exact (Nat.cast_le.mpr hq).trans h
  let Q := 100000*(S+1)^6
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨K,H,H/Q,hKD,Nat.mul_div_le _ _,?_,?_⟩
  · intro σ E hA hR
    refine ⟨one_le_HH n b K,?_,?_,?_⟩
    · rw [hA,hR,Nat.add_zero,matching_gap]
      have hd' : 1/(100000*((S:ℝ)+1)^6) ≤ 1/10 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have hY := one_le_pow₀ (show 1 ≤ (S:ℝ)+1 by simp) (n := 6)
        linarith only [hY]
      have hl : (9:ℝ)*H ≤ 10*(qDim p (n+b) n K (K+D):ℝ) := by
        have hlow := (hdim K le_rfl (by omega)).1
        have hdel := mul_le_mul_of_nonneg_right (hd.trans hd') hH
        unfold H b at *
        linarith only [hlow,hdel]
      exact_mod_cast hl
    · rw [hA,hR,matching_gap]
      have hu := (hupper η (by omega)).trans (mul_le_mul_of_nonneg_right heta hH)
      have hu' : (5:ℝ)*qDim p (n+b) n (K+η) (K+η) ≤ 6*(H:ℝ) := by linarith only [hu]
      exact_mod_cast hu'
    · intro s h
      rw [hA,hR,hR,matching_loss p _ _ _ _ (by omega), Nat.le_div_iff_mul_le hQ]
      have hl : (kerDim p (n+b) n (K+s) (K+D):ℝ) ≤ (H:ℝ)/(100000*((S:ℝ)+1)^6) := by
        refine le_trans (hdim (K+s) (by omega) (by omega)).2 ?_
        have hmul := mul_le_mul_of_nonneg_right hd hH
        refine hmul.trans ?_
        rw [div_mul_eq_mul_div, one_mul]
      have hh := (le_div_iff₀ (by positivity)).mp hl
      unfold Q
      exact_mod_cast hh
  · intro j hj
    rw [matching_gap,mul_comm (H:ℝ),show (j:ℝ)/(8*η) = τ*j by unfold τ; ring]
    exact hupper j hj

end TheoremP.Graded.Tail
