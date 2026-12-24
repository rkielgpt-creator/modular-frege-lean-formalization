module

public import TheoremP.SamplingColumns

@[expose] public section

/-!
# The sampling properties at the note's parameters (item 1 of the 6d−9 port list)

`sample_good_at`: with `t = 6 (r+1)`, at most `2^r` terms, `n ≥ 2^269 t²`, `M = K t n`,
`2^64 ≤ K ≤ 2^300`, `2^40 K t ≤ n`, columns `|Y| = M`, rows `M ≤ |X| ≤ 3 K t n`, sample sizes
`n ≤ a ≤ 2n` rows and `n` columns, every term with at most `4096 t M` edges, low parts with
degrees at most `M / (2^50 t)` on both sides, and at most `(2^r+1)^(k+1)` unions with `k = 2^20 t`,
there is a pair of subsets on which none of the bad events of `SampleBad` happens, with
thresholds `θ = M/(2^51 t)`, `u = 50 t`, `u₃ = n/2^14`.  The total failure bound is `15/32`.

`sample_good_at_two` adds the column sides of properties 1 and 2, under the extra
assumption `n |X| ≤ a M` (rows are sampled at rate at least `n/M`); total bound `19/32`.

`not_sampleBad_iff` unpacks a good sample into the four properties in positive form;
`class_degree` is the degree-class form of the second property (a row with more than `θ`
and at most `D` neighbours keeps fewer than `4 (n/|Y|) D`), which is what the note's
dyadic classes use.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light.Classes
open TheoremP.Light Finset Real Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

lemma exp_one_le_three : exp 1 ≤ 3 := by
  have := exp_one_lt_d9
  linarith

set_option exponentiation.threshold 600 in
theorem sample_bad_at (I : Finset ι) (J L : ι → Finset (α × β))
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
      (SampleBad I J L 𝒰 X Y ((M:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) a n) ≤ 15/32 := by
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
    have e1 : (I.card:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/16 := heavy_numeric ht hI
    have e2 : (I.card:ℝ) * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * ((M:ℝ)/(2^51*t))))) ≤
        1/16 := by
      have : 4*(((n:ℝ)/Y.card) * ((M:ℝ)/(2^51*t))) = (n:ℝ)/(2^49*t) := by
        rw [hYR]; field_simp; ring
      rw [this]
      exact heavy_degree_numeric ht hn hI hXu hK'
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
    have e4 : (I.card:ℝ) * (Y.card * (exp 1/4)^(4*((n:ℝ)/(2^49*t)))) ≤ 1/16 := by
      have hpow : (exp 1/4)^(4*((n:ℝ)/(2^49*t))) ≤ (exp 1/4)^((n:ℝ)/(2^49*t)) :=
        rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by
          have : (0:ℝ) ≤ (n:ℝ)/(2^49*t) := by positivity
          linarith)
      have hYc : Y.card ≤ 3*K*t*n := by rw [hY, hM, show 3*K*t*n = 3*(K*t*n) by ring]; omega
      refine le_trans ?_ (heavy_degree_numeric (Xc := Y.card) ht hn hI hYc hK')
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
    have e6 : (Y.card:ℝ) * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) ≤ 1/8 := by
      refine le_trans ?_ (four_numeric ht hk hn hYc hKn hU)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)) (by positivity)
    have e7 : (X.card:ℝ) * (𝒰.card * (2 * exp (-(n:ℝ)/2^15))) ≤ 1/8 :=
      four_numeric ht hk hn hXu hKn hU
    have hsplit : (I.card:ℝ) * (((exp 1*(8192*t*n)/((M:ℝ)/2^16))^(((M:ℝ)/2^16)/((M:ℝ)/(2^50*t)))
        + Y.card * (exp 1/4)^(4*((n:ℝ)/(2^49*t)))) +
        (exp 1*((n:ℝ)/2^16)/((n:ℝ)/2^14))^(((n:ℝ)/2^14)/(4*((n:ℝ)/(2^49*t))))) ≤
        1/64 + 1/16 + 1/64 := by
      have := add_le_add (add_le_add e3 e4) e5
      refine le_trans (le_of_eq ?_) this
      ring
    linarith

lemma tr_inter_card (J : Finset (α × β)) (X : Finset α) (Y : Finset β) :
    (tr J ∩ Y ×ˢ X).card = (J ∩ X ×ˢ Y).card := by
  have : tr J ∩ Y ×ˢ X = tr (J ∩ X ×ˢ Y) := by
    ext ⟨y, x⟩
    rw [mem_inter, mem_tr, mem_tr, mem_inter, mem_product, mem_product]
    tauto
  rw [this]
  exact card_map _

/-- **A good sample at the note's parameters, row sides.** -/
theorem sample_good_at (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) {r t n M K a k : ℕ}
    (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hn : 2^269*t^2 ≤ n) (hM : M = K*t*n)
    (hK : 2^64 ≤ K) (hK' : K ≤ 2^300) (hKn : 2^40*K*t ≤ n)
    (hY : Y.card = M) (hXl : M ≤ X.card) (hXu : X.card ≤ 3*K*t*n)
    (han : n ≤ a) (ha2 : a ≤ 2*n)
    (hJ : ∀ i ∈ I, (J i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hL : ∀ i ∈ I, (L i ∩ X ×ˢ Y).card ≤ 4096*t*M)
    (hrow : ∀ i ∈ I, ∀ x ∈ X, ((nbr (L i) x Y).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hcol : ∀ i ∈ I, ∀ y ∈ Y, ((nbc (L i) y X).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hk : k = 2^20*t) (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    (haX : a ≤ X.card) (hnY : n ≤ Y.card) :
    ∃ U V, U ⊆ X ∧ U.card = a ∧ V ⊆ Y ∧ V.card = n ∧
      ¬ SampleBad I J L 𝒰 X Y ((M:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) a n (U, V) := by
  have hne : (X.powersetCard a ×ˢ Y.powersetCard n).Nonempty := by
    rw [nonempty_product]
    exact ⟨powersetCard_nonempty.mpr haX, powersetCard_nonempty.mpr hnY⟩
  obtain ⟨q, hq, hgood⟩ := exists_good hne (lt_of_le_of_lt
    (sample_bad_at I J L 𝒰 X Y ht hI hn hM hK hK' hKn hY hXl hXu han ha2 hJ hL hrow hcol hk hU)
    (by norm_num))
  rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
  exact ⟨q.1, q.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2, hgood⟩

set_option exponentiation.threshold 600 in
/-- **A good sample at the note's parameters, rows and columns.** -/
theorem sample_good_at_two (I : Finset ι) (J L : ι → Finset (α × β))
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
    ∃ U V, U ⊆ X ∧ U.card = a ∧ V ⊆ Y ∧ V.card = n ∧
      ¬ SampleBad I J L 𝒰 X Y ((M:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) a n (U, V) ∧
      ¬ ColBad I J X Y ((M:ℝ)/(2^51*t)) (50*t) a (U, V) := by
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
  have e1 : (I.card:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/16 := heavy_numeric ht hI
  have e2 : (I.card:ℝ) * (Y.card * (exp 1/4)^(4*(((a:ℝ)/X.card) * ((M:ℝ)/(2^51*t))))) ≤
      1/16 := by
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
    refine le_trans ?_ (heavy_degree_numeric (Xc := Y.card) ht hn hI hYc hK')
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
      (by positivity)
  refine sample_good_two I J L 𝒰 X Y haX hnY (by omega) (B := 15/32)
    (θc := (M:ℝ)/(2^51*t)) (uc := 50*t) (νc := t) (by positivity)
    (sample_bad_at I J L 𝒰 X Y ht hI hn hM hK hK' hKn hY hXl hXu han ha2 hJ hL hrow hcol hk hU)
    hmean tR (by linarith) ?_
  linarith

/-- **What a good sample gives**, in positive form. -/
theorem not_sampleBad_iff (I : Finset ι) (J L : ι → Finset (α × β))
    (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) (θ u u₃ : ℝ) (a n : ℕ)
    (q : Finset α × Finset β) :
    ¬ SampleBad I J L 𝒰 X Y θ u u₃ a n q ↔
      (∀ i ∈ I, ((q.1 ∩ heavy (J i) X Y θ).card : ℝ) < u) ∧
      (∀ i ∈ I, ∀ x ∈ heavy (J i) X Y θ,
        ((q.2 ∩ nbr (J i) x Y).card : ℝ) < 4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card)) ∧
      (∀ i ∈ I, ((L i ∩ q.1 ×ˢ q.2).card : ℝ) < u₃) ∧
      ¬ colBad 𝒰 X Y a q.1 ∧ ¬ rowBad 𝒰 X Y n q.2 := by
  unfold SampleBad
  simp only [not_or, not_exists, not_and, not_le]

/-- **The degree-class form of the second property.**  On a good sample, a row of term `i`
with more than `θ` and at most `D` neighbours keeps fewer than `4 (n/|Y|) D` of them. -/
theorem class_degree {I : Finset ι} {J L : ι → Finset (α × β)}
    {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {θ u u₃ : ℝ} {a n : ℕ}
    {q : Finset α × Finset β} (hgood : ¬ SampleBad I J L 𝒰 X Y θ u u₃ a n q)
    {i : ι} (hi : i ∈ I) {x : α} (hx : x ∈ X) {D : ℝ}
    (hlo : θ < ((nbr (J i) x Y).card : ℝ)) (hhi : ((nbr (J i) x Y).card : ℝ) ≤ D) :
    ((q.2 ∩ nbr (J i) x Y).card : ℝ) < 4*(((n:ℝ)/Y.card) * D) := by
  have h := ((not_sampleBad_iff I J L 𝒰 X Y θ u u₃ a n q).mp hgood).2.1 i hi x
    (by unfold heavy; exact mem_filter.mpr ⟨hx, hlo⟩)
  refine lt_of_lt_of_le h ?_
  have : (0:ℝ) ≤ (n:ℝ)/Y.card := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hhi this]

end TheoremP.Light.Classes
