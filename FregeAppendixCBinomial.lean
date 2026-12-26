module

public import TheoremP.LightSampling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 600000

def successCount {X : Type} {L : ℕ} (G : X → Prop) (f : Fin L → X) : ℕ :=
  ((univ : Finset (Fin L)).filter fun i => G (f i)).card

/-- Direct product-space exponential lower tail for independent trials,
sufficient for the type-one count after conditioning out type-zero terms. -/
theorem independentLowerTail {X : Type} [Fintype X] [Nonempty X]
    (L k : ℕ) (G : X → Prop) :
    prob (univ : Finset (Fin L → X)) (fun f => successCount G f < k) ≤
      exp ((k:ℝ) - (L:ℝ) * (((univ : Finset X).filter G).card : ℝ) /
        (2*Fintype.card X)) := by
  let C : ℝ := Fintype.card X
  let g : ℝ := ((univ : Finset X).filter G).card
  let q := g/C
  let W (x : X) := if G x then exp (-1) else (1:ℝ)
  let B := (univ : Finset (Fin L → X)).filter fun f => successCount G f < k
  have hC : 0<C := by dsimp [C]; exact_mod_cast Fintype.card_pos
  have hg : 0≤g := by dsimp [g]; positivity
  have hq : 0 ≤ q := div_nonneg hg hC.le
  have hcount (f : Fin L → X) :
      (∑ i : Fin L, if G (f i) then (1:ℝ) else 0) = successCount G f := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hprod (f : Fin L → X) : (∏ i : Fin L, W (f i)) = exp (-(successCount G f : ℝ)) := by
    have he (x : X) : W x = exp (-(if G x then (1:ℝ) else 0)) := by
      dsimp [W]
      split_ifs <;> simp
    simp_rw [he]
    rw [← Real.exp_sum,Finset.sum_neg_distrib,hcount]
  have hsum : (∑ x : X,W x) ^ L = ∑ f : Fin L → X, exp (-(successCount G f : ℝ)) := by
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun f _=>hprod f
  have hmark : (B.card:ℝ)*exp (-(k:ℝ)) ≤ ∑ f : Fin L→X, exp (-(successCount G f:ℝ)) := by
    calc
      _ = ∑ _f∈B, exp (-(k:ℝ)) := by simp
      _ ≤ ∑ f∈B, exp (-(successCount G f:ℝ)) := by
        apply sum_le_sum
        intro f hf
        have hh := (mem_filter.mp hf).2
        exact exp_le_exp.mpr (by exact_mod_cast (show (-((k:ℤ))) ≤ -(successCount G f:ℤ) by omega))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hpart : g+(((univ : Finset X).filter fun x=>¬G x).card : ℝ)=C := by
    dsimp [g,C]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=(univ : Finset X)) G)
  have hw : ∑ x : X,W x = C-g*(1-exp (-1)) := by
    dsimp [W]
    rw [Finset.sum_ite]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change g*exp (-1)+(((univ : Finset X).filter fun x=>¬G x).card:ℝ) = _
    linarith
  have hE : exp (-1) ≤ 1/2 := by
    rw [exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
    linarith [Real.add_one_le_exp 1]
  have hfac : (∑ x : X,W x)/C ≤ exp (-q/2) := by
    rw [hw]
    have h1 : g*(1-exp (-1)) ≥ g/2 := by nlinarith
    have he : (C-g*(1-exp (-1)))/C ≤ 1-q/2 := by
      dsimp [q]
      apply (div_le_iff₀ hC).2
      field_simp
      nlinarith
    exact he.trans (by linarith [Real.add_one_le_exp (-q/2)])
  have hnonneg : 0≤(∑ x : X,W x)/C := by
    apply div_nonneg _ hC.le
    apply sum_nonneg
    intro x _
    dsimp [W]
    split_ifs <;> positivity
  have hp : ((∑ x : X,W x)/C)^L ≤ exp (-(L:ℝ)*q/2) := by
    calc
      _ ≤ (exp (-q/2))^L := pow_le_pow_left₀ hnonneg hfac _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [prob_count]
  change (B.card:ℝ)/((univ : Finset (Fin L→X)).card:ℝ) ≤ _
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  change (B.card:ℝ)/C^L ≤ exp ((k:ℝ)-(L:ℝ)*g/(2*C))
  have hmark' := hmark.trans_eq hsum.symm
  have hh : (B.card:ℝ)/C^L ≤ exp ((k:ℝ)-(L:ℝ)*q/2) := by
    rw [div_pow] at hp
    have hpow := (div_le_iff₀ (pow_pos hC L)).mp hp
    apply (div_le_iff₀ (pow_pos hC L)).2
    have hb := (le_div_iff₀ (exp_pos (-(k:ℝ)))).2 (hmark'.trans hpow)
    calc
      _ ≤ (exp (-(L:ℝ)*q/2)*C^L)/exp (-(k:ℝ)) := hb
      _ = (exp (-(L:ℝ)*q/2)/exp (-(k:ℝ)))*C^L := by ring
      _ = exp (-(L:ℝ)*q/2-(-(k:ℝ)))*C^L := by rw [Real.exp_sub]
      _ = _ := by congr 1; congr 1; ring
  convert hh using 1 <;> dsimp [q] <;> ring

#print axioms independentLowerTail
end FregeAppendixC

