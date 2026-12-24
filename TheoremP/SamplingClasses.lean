module

public import TheoremP.SamplingFour

@[expose] public section

/-!
# The first sampling property (item 1 of the unrestricted 6d−9 port list, part)

`AdaptiveSharp.md`, "Sampling", first property: "For each J, at most 100t vertices in all
classes combined remain free.  The original population is at most 16384 t²/ε and free
probability ≤ 2/(Kt)."

* `heavy J X Y θ`: the rows of `X` with more than `θ` neighbours in `Y` (the class vertices
  on the row side, `θ` the lowest class endpoint).
* `heavy_card`: Markov, `|heavy| * θ ≤ |J ∩ X × Y|`.
* `heavy_sampled`: for a family `J i`, `i ∈ I`, and a uniform `k`-subset `U` of `X`: if
  `(k / |X|) * |heavy (J i)| ≤ ν ≤ u`, some `J i` keeps at least `u` heavy rows with
  probability at most `|I| * (e ν / u) ^ u`.
* `heavy_numeric`: with `|I| ≤ 2^r`, `t = 6 (r+1)`, `ν = t`, `u = 50 t` the bound is at most
  `1/16`.  (`50 t` per side gives the note's `100 t`.)
* `heavy_mean`: the mean bound `(k / |X|) * |heavy| ≤ t` from `|J ∩ X × Y| ≤ 4096 t M`,
  `θ = M / (2^51 t)`, `k ≤ 2 n`, `|X| ≥ K t n`, `K ≥ 2^64`.

* `heavy_degree`: the second property, row side: no row above the threshold has four times
  its expected number of sampled neighbours, except with probability
  `|I| * |X| * (e/4) ^ (4 (n/|Y|) θ)`.

The column side is the same statement on the transposed board.  `heavy_degree_numeric` is its numerical
check.
* `low_edges`: the third property as a two-stage estimate with general parameters.

* `small_tail`: the generic numerical bound for its three tails.

Not here: the single statement that all four properties hold together at the note's
parameters (the pieces are here; the assembly is not).

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light.Classes
open TheoremP.Light
open Finset Real Classical

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The rows with more than `θ` neighbours. -/
def heavy (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset α :=
  X.filter fun x => θ < ((nbr J x Y).card : ℝ)

lemma sum_nbr (J : Finset (α × β)) (X : Finset α) (Y : Finset β) :
    ∑ x ∈ X, (nbr J x Y).card = (J ∩ X ×ˢ Y).card := by
  have h : (J ∩ X ×ˢ Y) = (X ×ˢ Y).filter (· ∈ J) := by
    ext q; simp [and_comm]
  rw [h, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [nbr, card_filter]

/-- **Markov.** -/
lemma heavy_card (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) :
    ((heavy J X Y θ).card : ℝ) * θ ≤ (J ∩ X ×ˢ Y).card := by
  rw [← sum_nbr J X Y, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _x ∈ heavy J X Y θ, θ ≤ ∑ x ∈ heavy J X Y θ, ((nbr J x Y).card : ℝ) :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ X, ((nbr J x Y).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

/-- **First sampling property, row side.** -/
theorem heavy_sampled {ι : Type} (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α)
    (Y : Finset β) (θ : ℝ) {k : ℕ} (hk : k ≤ X.card) {u ν : ℝ}
    (hν : ∀ i ∈ I, ((k:ℝ)/X.card) * (heavy (J i) X Y θ).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (X.powersetCard k)
        (fun U => ∃ i ∈ I, u ≤ ((U ∩ heavy (J i) X Y θ).card : ℝ)) ≤
      I.card * (exp 1*ν/u)^u :=
  count_union I X (fun i => heavy (J i) X Y θ) (fun _ _ => filter_subset _ _) hk hν hp hu

/-- The bound is small: `2^r * (e/50)^(50 t) ≤ 1/16` for `t = 6 (r+1)`. -/
theorem heavy_numeric {r t c : ℕ} (ht : t = 6*(r+1)) (hc : c ≤ 2^r) :
    (c:ℝ) * (exp 1*(t:ℝ)/(50*t))^(50*(t:ℝ)) ≤ 1/16 := by
  have ht0 : (0:ℝ) < t := by rw [ht]; positivity
  have e1 : exp 1*(t:ℝ)/(50*t) = exp 1/50 := by field_simp
  have h2 : exp 1/50 ≤ 1/2 := by linarith [exp_one_lt_three]
  have h3 : (exp 1/50)^(50*(t:ℝ)) ≤ (1/2:ℝ)^(50*(t:ℝ)) :=
    rpow_le_rpow (by positivity) h2 (by positivity)
  have h4 : (1/2:ℝ)^(50*(t:ℝ)) = (1/2:ℝ)^(50*t) := by
    rw [← rpow_natCast]; push_cast; rfl
  have h5 : (1/2:ℝ)^(50*t) ≤ (1/2:ℝ)^(r+4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc' : (c:ℝ) ≤ 2^r := by exact_mod_cast hc
  rw [e1]
  calc (c:ℝ) * (exp 1/50)^(50*(t:ℝ)) ≤ 2^r * (1/2:ℝ)^(r+4) :=
        mul_le_mul hc' (h3.trans (h4.le.trans h5)) (by positivity) (by positivity)
    _ = 1/16 := by
        rw [pow_add, one_div, inv_pow, inv_pow]
        field_simp
        norm_num

/-- The mean bound at the note's parameters. -/
theorem heavy_mean (J : Finset (α × β)) (X : Finset α) (Y : Finset β) {t n M K k : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hM : M = K*t*n) (hK : 2^64 ≤ K)
    (hJ : (J ∩ X ×ˢ Y).card ≤ 4096*t*M) (hX : M ≤ X.card) (hk : k ≤ 2*n) :
    ((k:ℝ)/X.card) * (heavy J X Y ((M:ℝ)/(2^51*t))).card ≤ t := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have hM0 : (0:ℝ) < M := by rw [hM]; push_cast; positivity
  have hXc : (0:ℝ) < X.card := lt_of_lt_of_le hM0 (by exact_mod_cast hX)
  have hθ : (0:ℝ) < (M:ℝ)/(2^51*t) := by positivity
  have hcard := heavy_card J X Y ((M:ℝ)/(2^51*t))
  have hJ' : ((J ∩ X ×ˢ Y).card : ℝ) ≤ 4096*t*M := by exact_mod_cast hJ
  have hpop : ((heavy J X Y ((M:ℝ)/(2^51*t))).card : ℝ) ≤ 2^63*t^2 := by
    have h1 := hcard.trans hJ'
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    have : ((heavy J X Y ((M:ℝ)/(2^51*t))).card : ℝ) * M ≤ (2^63*t^2) * M := by
      nlinarith
    exact le_of_mul_le_mul_right this hM0
  have hk' : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
  have hKr : (2:ℝ)^64 ≤ K := by exact_mod_cast hK
  have hXM : (K:ℝ)*t*n ≤ X.card := by
    have : (M:ℝ) ≤ X.card := by exact_mod_cast hX
    rw [hM] at this; push_cast at this; exact this
  rw [div_mul_eq_mul_div, div_le_iff₀ hXc]
  calc (k:ℝ) * (heavy J X Y ((M:ℝ)/(2^51*t))).card ≤ (2*n) * (2^63*t^2) :=
        mul_le_mul hk' hpop (Nat.cast_nonneg _) (by positivity)
    _ = t * (2^64*t*n) := by ring
    _ ≤ t * (K*t*n) := by
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKr ht0.le) hn0.le
    _ ≤ t * X.card := mul_le_mul_of_nonneg_left hXM ht0.le

/-! ### The second property: the free degree of a class vertex -/

/-- **Second sampling property, row side.**  For a uniform `n`-subset `V` of `Y`, some term
`J i` and some row `x` above the threshold `θ` has at least four times its expected number
of sampled neighbours with probability at most `|I| * |X| * (e/4) ^ (4 (n/|Y|) θ)`.
(The note asks for `8 · 2^{-i} n` in class `i`, which is at least four times the mean.) -/
theorem heavy_degree {ι : Type} (I : Finset ι) (J : ι → Finset (α × β)) (X : Finset α)
    (Y : Finset β) {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} (hn : n ≤ Y.card) (hn0 : 0 < n) :
    prob (Y.powersetCard n)
        (fun V => ∃ i ∈ I, ∃ x ∈ heavy (J i) X Y θ,
          4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((V ∩ nbr (J i) x Y).card : ℝ)) ≤
      I.card * (X.card * (exp 1/4)^(4*(((n:ℝ)/Y.card) * θ))) := by
  have hY : (0:ℝ) < Y.card := by
    have : 0 < Y.card := lt_of_lt_of_le hn0 hn
    exact_mod_cast this
  have hq : (0:ℝ) < (n:ℝ)/Y.card := div_pos (by exact_mod_cast hn0) hY
  have hbase0 : (0:ℝ) < exp 1/4 := by positivity
  have hbase1 : exp 1/4 ≤ 1 := by linarith [exp_one_lt_three]
  refine (prob_union _ I _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  refine (prob_union _ (heavy (J i) X Y θ) _).trans ?_
  have hsub : ∑ x ∈ heavy (J i) X Y θ, prob (Y.powersetCard n)
      (fun V => 4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) ≤ ((V ∩ nbr (J i) x Y).card : ℝ)) ≤
      ∑ _x ∈ heavy (J i) X Y θ, (exp 1/4)^(4*(((n:ℝ)/Y.card) * θ)) := by
    refine sum_le_sum fun x hx => ?_
    have hdeg : θ < ((nbr (J i) x Y).card : ℝ) := (mem_filter.mp hx).2
    have hν : 0 < ((n:ℝ)/Y.card) * (nbr (J i) x Y).card := mul_pos hq (lt_of_le_of_lt hθ hdeg)
    have h := count_tail hn (nbr (J i) x Y) (filter_subset _ _) le_rfl hν
      (u := 4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card)) (by linarith)
    have e : exp 1*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card) /
        (4*(((n:ℝ)/Y.card) * (nbr (J i) x Y).card)) = exp 1/4 := by
      rw [mul_div_mul_right _ _ hν.ne']
    rw [e] at h
    refine h.trans (rpow_le_rpow_of_exponent_ge hbase0 hbase1 ?_)
    have := mul_le_mul_of_nonneg_left hdeg.le hq.le
    linarith
  refine hsub.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)

set_option exponentiation.threshold 600 in
/-- **Numerical check of the second property.**  At `θ = M / (2^51 t)` and `|Y| = M` the
exponent is `n / (2^49 t)`; with `t = 6 (r+1)`, `n ≥ 2^269 t²`, at most `2^r` terms and at
most `3 K t n` rows, `K ≤ 2^300`, the bound is at most `1/16`. -/
theorem heavy_degree_numeric {r t n K c Xc : ℕ} (ht : t = 6*(r+1)) (hn : 2^269*t^2 ≤ n)
    (hc : c ≤ 2^r) (hX : Xc ≤ 3*K*t*n) (hK : K ≤ 2^300) :
    (c:ℝ) * (Xc * (exp 1/4)^((n:ℝ)/(2^49*t))) ≤ 1/16 := by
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
  have hle1 : exp (-(2*w)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hX0 : (0:ℝ) ≤ Xc := Nat.cast_nonneg _
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  calc (c:ℝ) * (Xc * (exp 1/4)^((n:ℝ)/(2^49*t)))
      ≤ exp w * ((exp (3*w)/16) * exp (-(6*w))) := by
        refine mul_le_mul hcle ?_ (by positivity) (exp_pos _).le
        exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
    _ = (exp (-w) * exp w) * (exp (-(3*w)) * exp (3*w)) * exp (-(2*w)) / 16 := by
        rw [hsplit]; ring
    _ ≤ 1/16 := by rw [i1, i3]; linarith

/-! ### The third property: few free low edges (two stages) -/

lemma sum_nbc (L : Finset (α × β)) (U : Finset α) (V : Finset β) :
    ∑ y ∈ V, (nbc L y U).card = (L ∩ U ×ˢ V).card := by
  have h : (L ∩ U ×ˢ V) = (U ×ˢ V).filter (· ∈ L) := by
    ext q; simp [and_comm]
  rw [h, card_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  rw [nbc, card_filter]

lemma nbc_sub {L : Finset (α × β)} {X U : Finset α} (hU : U ⊆ X) (y : β) :
    U ∩ nbc L y X = nbc L y U := by
  ext x
  simp only [nbc, mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hU h.1, h.2⟩⟩

/-- **Third sampling property (two stages).**  `L` is a set of edges whose row degrees are
at most `A`.  Sample `a` rows `U` and `n` columns `V` uniformly and independently.  Then
`L` keeps at least `u₃` edges inside `U × V` with probability at most the sum of three
tails: the degree sum on the sampled rows reaches `u₁`; some column has `4 ν₂` neighbours
in the sampled rows; and, given neither, the column sample reaches `u₃`. -/
theorem low_edges (L : Finset (α × β)) (X : Finset α) (Y : Finset β) {a n : ℕ}
    (ha : a ≤ X.card) (hn : n ≤ Y.card) {A ν₁ u₁ ν₂ ν₃ u₃ : ℝ} (hA : 0 < A)
    (hrow : ∀ x ∈ X, ((nbr L x Y).card : ℝ) ≤ A)
    (hν₁ : ((a:ℝ)/X.card) * (L ∩ X ×ˢ Y).card ≤ ν₁) (h1p : 0 < ν₁) (h1u : ν₁ ≤ u₁)
    (hν₂ : ∀ y ∈ Y, ((a:ℝ)/X.card) * (nbc L y X).card ≤ ν₂) (h2p : 0 < ν₂)
    (hν₃ : ((n:ℝ)/Y.card) * u₁ ≤ ν₃) (h3p : 0 < ν₃) (h3u : ν₃ ≤ u₃) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n)
        (fun q => u₃ ≤ ((L ∩ q.1 ×ˢ q.2).card : ℝ)) ≤
      ((exp 1*ν₁/u₁)^(u₁/A) + Y.card * (exp 1/4)^(4*ν₂)) + (exp 1*ν₃/u₃)^(u₃/(4*ν₂)) := by
  let Bad : Finset α → Prop := fun U =>
    u₁ ≤ ∑ x ∈ U, ((nbr L x Y).card : ℝ) ∨ ∃ y ∈ Y, 4*ν₂ ≤ ((U ∩ nbc L y X).card : ℝ)
  have hXp : (0:ℝ) < (X.powersetCard a).card := pop_pos ha
  have hYp : (0:ℝ) < (Y.powersetCard n).card := pop_pos hn
  have hbad : prob (X.powersetCard a) Bad ≤
      (exp 1*ν₁/u₁)^(u₁/A) + Y.card * (exp 1/4)^(4*ν₂) := by
    refine (prob_or _ _ _).trans (add_le_add ?_ ?_)
    · refine optimized_tail ha hA (fun x => ((nbr L x Y).card : ℝ))
        (fun x hx => ⟨Nat.cast_nonneg _, hrow x hx⟩) ?_ h1p h1u
      rw [← Nat.cast_sum, sum_nbr]; exact hν₁
    · exact count_union_four Y X (fun y => nbc L y X) (fun _ _ => filter_subset _ _) ha hν₂ h2p
  have hu3 : 0 < u₃ := h3p.trans_le h3u
  refine conditional hXp hYp _ hbad (rpow_nonneg (by positivity) _) ?_
  intro U hU hgood
  have hUX : U ⊆ X := (mem_powersetCard.mp hU).1
  have hg1 : ∑ x ∈ U, ((nbr L x Y).card : ℝ) < u₁ := lt_of_not_ge fun h => hgood (Or.inl h)
  have hg2 : ∀ y ∈ Y, ((nbc L y U).card : ℝ) < 4*ν₂ := by
    intro y hy
    rw [← nbc_sub hUX y]
    exact lt_of_not_ge fun h => hgood (Or.inr ⟨y, hy, h⟩)
  have hsum : ∑ y ∈ Y, ((nbc L y U).card : ℝ) < u₁ := by
    rw [← Nat.cast_sum, sum_nbc, ← sum_nbr L U Y, Nat.cast_sum]; exact hg1
  have hq : (0:ℝ) ≤ (n:ℝ)/Y.card := by positivity
  have h := optimized_tail hn (A := 4*ν₂) (by linarith) (fun y => ((nbc L y U).card : ℝ))
    (fun y hy => ⟨Nat.cast_nonneg _, (hg2 y hy).le⟩)
    ((mul_le_mul_of_nonneg_left hsum.le hq).trans hν₃) h3p h3u
  refine le_trans (prob_mono fun V _ hV => ?_) h
  have : ∑ y ∈ V, ((nbc L y U).card : ℝ) = ((L ∩ U ×ˢ V).card : ℝ) := by
    rw [← Nat.cast_sum, sum_nbc]
  rw [this]; exact hV

/-- **A generic small tail.**  For at most `2^r` terms, a base `q ≤ 3/4` and an exponent
`x ≥ 4 (r + 6)`, `c * q ^ x ≤ 1/64`.  All three tails of `low_edges` have this shape at the
note's parameters (exponents `2^34 t`, `n / (2^47 t)` and `2^33 t`, bases at most `e/4`). -/
theorem small_tail {r c : ℕ} {q x : ℝ} (hc : c ≤ 2^r) (hq0 : 0 < q) (hq : q ≤ 3/4)
    (hx : 4*((r:ℝ)+6) ≤ x) : (c:ℝ) * q^x ≤ 1/64 := by
  have h1 : q^x ≤ q^(4*((r:ℝ)+6)) := rpow_le_rpow_of_exponent_ge hq0 (by linarith) hx
  have h2 : q^(4*((r:ℝ)+6)) ≤ (3/4:ℝ)^(4*((r:ℝ)+6)) :=
    rpow_le_rpow hq0.le hq (by positivity)
  have h3 : (3/4:ℝ)^(4*((r:ℝ)+6)) = ((3/4:ℝ)^4)^(r+6) := by
    rw [← pow_mul, ← rpow_natCast]; push_cast; rfl
  have h4 : ((3/4:ℝ)^4)^(r+6) ≤ (1/2:ℝ)^(r+6) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hc' : (c:ℝ) ≤ 2^r := by exact_mod_cast hc
  calc (c:ℝ) * q^x ≤ 2^r * (1/2:ℝ)^(r+6) :=
        mul_le_mul hc' (h1.trans (h2.trans (h3.le.trans h4))) (by positivity) (by positivity)
    _ = 1/64 := by
        rw [pow_add, one_div, inv_pow, inv_pow]
        field_simp
        norm_num

/-- An event of probability below one fails somewhere. -/
theorem exists_good {γ : Type} {s : Finset γ} {B : γ → Prop} (hs : s.Nonempty)
    (h : prob s B < 1) : ∃ x ∈ s, ¬ B x := by
  by_contra hcon
  push Not at hcon
  have hf : s.filter B = s := filter_true_of_mem hcon
  have hc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [prob_count, hf, div_self hc.ne'] at h
  exact lt_irrefl _ h

end TheoremP.Light.Classes
