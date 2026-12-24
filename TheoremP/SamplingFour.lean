module

public import TheoremP.LightAdditive
public import TheoremP.LightProb

@[expose] public section

/-!
# The fourth sampling property (item 1 of the unrestricted 6d−9 port list, part)

`AdaptiveSharp.md`, "Sampling", fourth property: for every union `G` in a family `𝒰` of edge
sets and every vertex, the degree of the vertex into the sampled opposite side, divided by
the sample size, differs from its degree in `G` divided by the size of the original opposite
side by less than `1/64`.

* `nbr G x Y`: the neighbours of the row `x` in `Y`.
* `row_density_bad`: the event that some row `x ∈ X` and some `G ∈ 𝒰` deviate by `n/64`.
* `row_density_prob`: for a uniform `n`-subset `V` of `Y`,
  `P(bad) ≤ |X| * |𝒰| * 2 exp (-n / 2^15)`.
* `col_density_prob`: the same for columns and a uniform subset of rows.
* `density_both`: on the product sample `(U, V)`, both fail with probability at most the
  sum.
* `count_union`, `count_union_four`: the union of multiplicative tails that gives the first
  two properties (few class vertices stay free; bounded free degree of a class vertex).

Not here: the instantiation of the first two properties with the degree classes, the third
property (free low edges, a two-stage estimate), the passage
from a uniform pair of subsets to a uniform restriction.

* `four_numeric`: the union bound of the fourth property is at most `1/8` at `n ≥ 2^269 t²`,
  `k = 2^20 t`, with at most `3 K t n` vertices and `2^40 K t ≤ n`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace TheoremP.Light
open Finset Real Classical

variable {α β γ : Type} [DecidableEq α] [DecidableEq β]

/-- The neighbours of the row `x` in `Y`. -/
def nbr (G : Finset (α × β)) (x : α) (Y : Finset β) : Finset β := Y.filter fun y => (x, y) ∈ G

/-- The neighbours of the column `y` in `X`. -/
def nbc (G : Finset (α × β)) (y : β) (X : Finset α) : Finset α := X.filter fun x => (x, y) ∈ G

/-- Some row deviates. -/
def rowBad (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) (n : ℕ)
    (V : Finset β) : Prop :=
  ∃ x ∈ X, ∃ G ∈ 𝒰,
    (n:ℝ)/64 ≤ |((V ∩ nbr G x Y).card : ℝ) - ((n:ℝ)/Y.card) * (nbr G x Y).card|

/-- Some column deviates. -/
def colBad (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β) (a : ℕ)
    (U : Finset α) : Prop :=
  ∃ y ∈ Y, ∃ G ∈ 𝒰,
    (a:ℝ)/64 ≤ |((U ∩ nbc G y X).card : ℝ) - ((a:ℝ)/X.card) * (nbc G y X).card|

/-- **Fourth sampling property, rows.** -/
theorem row_density_prob (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β)
    {n : ℕ} (hn : n ≤ Y.card) :
    prob (Y.powersetCard n) (rowBad 𝒰 X Y n) ≤
      X.card * (𝒰.card * (2 * exp (-(n:ℝ)/2^15))) := by
  unfold rowBad
  refine (prob_union _ X _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ => ?_
  refine (prob_union _ 𝒰 _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun G _ => density_tail_64 hn (nbr G x Y) (filter_subset _ _)

/-- **Fourth sampling property, columns.** -/
theorem col_density_prob (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β)
    {a : ℕ} (ha : a ≤ X.card) :
    prob (X.powersetCard a) (colBad 𝒰 X Y a) ≤
      Y.card * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) := by
  unfold colBad
  refine (prob_union _ Y _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y _ => ?_
  refine (prob_union _ 𝒰 _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun G _ => density_tail_64 ha (nbc G y X) (filter_subset _ _)

/-- **Fourth sampling property on the product sample.** -/
theorem density_both (𝒰 : Finset (Finset (α × β))) (X : Finset α) (Y : Finset β)
    {a n : ℕ} (ha : a ≤ X.card) (hn : n ≤ Y.card) :
    prob (X.powersetCard a ×ˢ Y.powersetCard n)
        (fun q => colBad 𝒰 X Y a q.1 ∨ rowBad 𝒰 X Y n q.2) ≤
      Y.card * (𝒰.card * (2 * exp (-(a:ℝ)/2^15))) +
      X.card * (𝒰.card * (2 * exp (-(n:ℝ)/2^15))) := by
  have hY : (0:ℝ) < (Y.powersetCard n).card := pop_pos hn
  have hX : (0:ℝ) < (X.powersetCard a).card := pop_pos ha
  refine (prob_or _ _ _).trans (add_le_add ?_ ?_)
  · rw [prob_const _ _ hY (colBad 𝒰 X Y a)]
    exact col_density_prob 𝒰 X Y ha
  · rw [prob_flip, prob_const _ _ hX (rowBad 𝒰 X Y n)]
    exact row_density_prob 𝒰 X Y hn

/-! ### The first two sampling properties: a union of multiplicative tails -/

/-- **Union of count tails.**  For a family of subsets `D i` of the population, each with
expected sampled count at most `ν ≤ u`, some `D i` gets at least `u` sampled points with
probability at most `|I| * (e ν / u) ^ u`.  (First property: `D` the class vertices of one
term, `u = 100 t`.  Second property: `D` the neighbours of one class vertex, `u = 4 ν`.) -/
theorem count_union {ι : Type} (I : Finset ι) (s : Finset α) (D : ι → Finset α)
    (hD : ∀ i ∈ I, D i ⊆ s) {k : ℕ} (hk : k ≤ s.card) {u ν : ℝ}
    (hν : ∀ i ∈ I, ((k:ℝ)/s.card) * (D i).card ≤ ν) (hp : 0 < ν) (hu : ν ≤ u) :
    prob (s.powersetCard k) (fun v => ∃ i ∈ I, u ≤ ((v ∩ D i).card : ℝ)) ≤
      I.card * (exp 1*ν/u)^u := by
  refine (prob_union _ I _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => count_tail hk (D i) (hD i hi) (hν i hi) hp hu

/-- The second property's shape: at four times the mean bound the tail is `(e/4) ^ (4 ν)`. -/
theorem count_union_four {ι : Type} (I : Finset ι) (s : Finset α) (D : ι → Finset α)
    (hD : ∀ i ∈ I, D i ⊆ s) {k : ℕ} (hk : k ≤ s.card) {ν : ℝ}
    (hν : ∀ i ∈ I, ((k:ℝ)/s.card) * (D i).card ≤ ν) (hp : 0 < ν) :
    prob (s.powersetCard k) (fun v => ∃ i ∈ I, 4*ν ≤ ((v ∩ D i).card : ℝ)) ≤
      I.card * (exp 1/4)^(4*ν) := by
  have h := count_union I s D hD hk hν hp (u := 4*ν) (by linarith)
  have e : exp 1*ν/(4*ν) = exp 1/4 := by field_simp
  rwa [e] at h

/-! ### The union bound is small at the note's parameters -/

/-- **Numerical check of the fourth property's union bound.**  With `t = 6 (r+1)`,
`k = 2^20 t`, `n ≥ 2^269 t²`, at most `(2^r + 1)^(k+1)` unions and at most `P ≤ 3 K t n`
vertices where `2^40 K t ≤ n`, the bound `P * (|𝒰| * 2 exp (-n / 2^15))` is at most `1/8`. -/
theorem four_numeric {r t k n K P Uc : ℕ} (ht : t = 6*(r+1)) (hk : k = 2^20*t)
    (hn : 2^269*t^2 ≤ n) (hP : P ≤ 3*K*t*n) (hK : 2^40*K*t ≤ n)
    (hU : Uc ≤ (2^r+1)^(k+1)) :
    (P:ℝ) * (Uc * (2 * exp (-(n:ℝ)/2^15))) ≤ 1/8 := by
  set x : ℝ := (n:ℝ)/2^16 with hx
  have hx0 : 0 ≤ x := by positivity
  have hsplit : exp (-(n:ℝ)/2^15) = exp (-x) * exp (-x) := by
    rw [← exp_add]; congr 1; rw [hx]; ring
  -- the unions
  have hUle : (Uc:ℝ) ≤ exp x := by
    have h1 : (Uc:ℝ) ≤ ((2:ℝ)^(r+1))^(k+1) := by
      have : (2^r+1)^(k+1) ≤ (2^(r+1))^(k+1) :=
        Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := r); omega) _
      exact_mod_cast hU.trans this
    have h2 : ((2:ℝ)^(r+1))^(k+1) ≤ exp (((r+1)*(k+1) : ℕ) : ℝ) := by
      rw [← pow_mul, ← exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
    have h3 : (((r+1)*(k+1) : ℕ) : ℝ) ≤ x := by
      rw [hx, le_div_iff₀ (by positivity)]
      have : (r+1)*(k+1)*2^16 ≤ n := by
        have h4 : (r+1)*(k+1) ≤ t*(2^21*t) := by
          refine Nat.mul_le_mul (by omega) ?_
          rw [hk]; have : 1 ≤ t := by omega
          nlinarith
        calc (r+1)*(k+1)*2^16 ≤ t*(2^21*t)*2^16 := Nat.mul_le_mul_right _ h4
          _ = 2^37*t^2 := by ring
          _ ≤ 2^269*t^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          _ ≤ n := hn
      exact_mod_cast this
    exact h1.trans (h2.trans (exp_le_exp.mpr h3))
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
      ≤ (exp x/16) * (exp x * (2 * (exp (-x) * exp (-x)))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hUle (by positivity)
    _ = (exp (-x) * exp x)^2/8 := by ring
    _ = 1/8 := by rw [hinv]; norm_num

end TheoremP.Light
