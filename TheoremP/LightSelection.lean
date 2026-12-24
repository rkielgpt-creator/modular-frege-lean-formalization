module

public import TheoremP.LightHeavy
public import TheoremP.LightNested
public import TheoremP.LightFirst

@[expose] public section
/-!
# Choosing a common intermediate board

First hit or thin every original forbidden set deterministically.
Then choose intermediate row and column sets on which every surviving
term has few heavy vertices, and on which the probability of any final
light-count failure remains below one half.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical Real
set_option exponentiation.threshold 512

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]
variable {r t n b : ℕ}

def weight (F : Finset (α × β)) (x : α) (y : β) : ℝ := if (x,y) ∈ F then 1 else 0

lemma weight_bounds (F : Finset (α × β)) (x : α) (y : β) :
    0 ≤ weight F x y ∧ weight F x y ≤ 1 := by unfold weight; split <;> norm_num

lemma mass_eq (F : Finset (α × β)) (X : Finset α) (Y : Finset β) :
    mass (weight F) X Y = ((F ∩ X ×ˢ Y).card:ℝ) := by
  have he : F ∩ X ×ˢ Y = (X ×ˢ Y).filter (· ∈ F) := by ext; simp [and_comm]
  rw [he,card_filter,Nat.cast_sum,sum_product]
  simp [mass,weight]

omit [DecidableEq α] [DecidableEq β] in
lemma small_family (I : Finset ι) (hI : I.card ≤ 2^r) (ht : t = 6*(r+1)) :
    4*(I.card:ℝ) < exp (4*t:ℝ) := by
  calc
    _ ≤ 4*(2:ℝ)^r := by exact_mod_cast Nat.mul_le_mul_left 4 hI
    _ = (2:ℝ)^(r+2) := by rw [pow_add]; ring
    _ ≤ (exp 1)^(r+2) := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
    _ = exp (((r+2:ℕ):ℝ)*1) := (exp_nat_mul _ _).symm
    _ < _ := exp_lt_exp.mpr (by rw [ht]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r])

def heavyBad (t n : ℕ) (I : Finset ι) (F : ι → Finset (α × β))
    (X : Finset α) (Y : Finset β) (p : Finset α × Finset β) :=
  ∃ i ∈ I, 2^19*(t:ℝ) ≤ heavy (inner t n) X Y (weight (F i)) p.1 p.2

def lightBad (t n : ℕ) (I : Finset ι) (F : ι → Finset (α × β))
    (X : Finset α) (Y : Finset β) (p : Finset α × Finset β) :=
  ∃ i ∈ I, (n:ℝ)/2^20 < mass (residual (inner t n) X Y (weight (F i))) p.1 p.2

set_option maxHeartbeats 900000 in
theorem intermediate (ht : t = 6*(r+1)) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (I : Finset ι) (hI : I.card ≤ 2^r) (F : ι → Finset (α × β))
    (X : Finset α) (Y : Finset β) (hX : X.card = outer t n+b) (hY : Y.card = outer t n)
    (hsmall : ∀ i ∈ I, (↑(F i ∩ X ×ˢ Y).card:ℝ) ≤ 24*t*outer t n) :
    ∃ p ∈ X.powersetCard (inner t n+b) ×ˢ Y.powersetCard (inner t n),
      ¬ heavyBad t n I F X Y p ∧
      prob (p.1.powersetCard (n+b) ×ˢ p.2.powersetCard n) (lightBad t n I F X Y) < 1/2 := by
  have ht' : 6 ≤ t := by omega
  obtain ⟨-,hm,hM⟩ := scale_order ht' hn
  have hmass (i : ι) (hi : i ∈ I) :
      mass (weight (F i)) X Y ≤ 2^12*(t:ℝ)*outer t n := by
    rw [mass_eq]
    exact (hsmall _ hi).trans (by gcongr; norm_num)
  apply select_middle X Y _ _ (by omega) hm (by omega) (by omega)
  have hh : prob (X.powersetCard (inner t n+b) ×ˢ Y.powersetCard (inner t n))
      (heavyBad t n I F X Y) ≤ I.card * (2 * exp (-4*t:ℝ)) := by
    unfold heavyBad
    refine (prob_union (X.powersetCard (inner t n+b) ×ˢ Y.powersetCard (inner t n)) I (fun i p =>
      2^19*(t:ℝ) ≤ heavy (inner t n) X Y (weight (F i)) p.1 p.2)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => heavy_count ht' hn hb X Y hX hY (weight (F i))
      (fun _ _ _ _ => (weight_bounds _ _ _).1) (hmass i hi)
  have hl : prob (X.powersetCard (n+b) ×ˢ Y.powersetCard n)
      (lightBad t n I F X Y) ≤ I.card * exp (-4*t:ℝ) := by
    unfold lightBad
    refine (prob_union (X.powersetCard (n+b) ×ˢ Y.powersetCard n) I (fun i p => (n:ℝ)/2^20 <
      mass (residual (inner t n) X Y (weight (F i))) p.1 p.2)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => residual_count ht' hn hb X Y hX hY (weight (F i))
      (fun _ _ _ _ => weight_bounds _ _ _) (hmass i hi)
  have he : 4*(I.card:ℝ)*exp (-4*t:ℝ) < 1 := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    exact small_family I hI ht
  linarith only [hh,hl,he]

/-- A simultaneous restriction statement in the original parameters.
After either endpoint set is chosen, a bijection on the deleted labels
supplies the corresponding partial matching. -/
theorem common_board (ht : t = 6*(r+1)) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (I : Finset ι) (hI : I.card ≤ 2^r) (F : ι → Finset (α × β))
    (X : Finset α) (Y : Finset β) (hX : X.card = 2*outer t n+b)
    (hY : Y.card = 2*outer t n) :
    ∃ H U V, Restricts X Y (outer t n) H U V ∧ U.card = outer t n+b ∧ V.card = outer t n ∧
    ∃ p ∈ U.powersetCard (inner t n+b) ×ˢ V.powersetCard (inner t n),
      let J := I.filter (fun i => Disjoint (F i) H)
      ¬ heavyBad t n J F U V p ∧
      prob (p.1.powersetCard (n+b) ×ˢ p.2.powersetCard n) (lightBad t n J F U V) < 1/2 := by
  have ht' : 6 ≤ t := by omega
  obtain ⟨hn1,hm,hM⟩ := scale_order ht' hn
  have he := small_family I hI ht
  obtain ⟨H,U,V,hr,hu,hv,hf⟩ := first_restriction F (I:=I)
    (by omega : 1 ≤ t) (by omega : 0 < outer t n) (by omega : b ≤ outer t n) hX hY
    (by linarith [Nat.cast_nonneg (α:=ℝ) I.card])
  refine ⟨H,U,V,hr,hu,hv,?_⟩
  let J := I.filter (fun i => Disjoint (F i) H)
  exact intermediate ht hn hb J ((card_filter_le _ _).trans hI) F U V hu hv
    (fun i hi => hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

end TheoremP.Light
