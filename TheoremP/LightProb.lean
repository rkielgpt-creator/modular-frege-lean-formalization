module

public import TheoremP.LightSampling

@[expose] public section
noncomputable section
namespace TheoremP.Light
open Finset Real Classical

variable {α β ι : Type} {s : Finset α} {t : Finset β}
  {E F : α → Prop} {a b : ℝ}

lemma prob_mono (h : ∀ x ∈ s, E x → F x) : prob s E ≤ prob s F := by
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

lemma prob_le_one (s : Finset α) (E : α → Prop) : prob s E ≤ 1 := by
  by_cases h : s = ∅
  · simp [prob,h]
  rw [prob,div_le_iff₀ (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)),one_mul]
  exact_mod_cast card_filter_le _ _

lemma prob_nonneg (s : Finset α) (E : α → Prop) : 0 ≤ prob s E := by
  unfold prob
  positivity

lemma prob_or (s : Finset α) (E F : α → Prop) :
    prob s (fun x => E x ∨ F x) ≤ prob s E + prob s F := by
  rw [prob_count,prob_count,prob_count,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he : s.filter (fun x => E x ∨ F x) = s.filter E ∪ s.filter F := by
    ext x; simp; tauto
  rw [he]
  exact_mod_cast card_union_le _ _

lemma prob_union (s : Finset α) (I : Finset ι) (G : ι → α → Prop) :
    prob s (fun x => ∃ i ∈ I, G i x) ≤ ∑ i ∈ I, prob s (G i) := by
  induction I using Finset.induction_on with
  | empty => simp [prob]
  | @insert i I hi ih =>
    rw [sum_insert hi]
    calc
      _ ≤ prob s (fun x => G i x ∨ ∃ j ∈ I, G j x) := by
        refine prob_mono (fun x _ hx => ?_)
        simpa using hx
      _ ≤ _ := (prob_or _ _ _).trans (add_le_add le_rfl ih)

lemma prob_flip (s : Finset α) (t : Finset β) (G : α × β → Prop) :
    prob (s ×ˢ t) G = prob (t ×ˢ s) (fun y => G (y.2,y.1)) := by
  rw [prob_sum,prob_sum,Finset.sum_product,Finset.sum_product,card_product,card_product,
    Nat.mul_comm t.card, Finset.sum_comm]
  
lemma prob_const (s : Finset α) (t : Finset β) (ht : (0:ℝ) < t.card) (G : α → Prop) :
    prob (s ×ˢ t) (fun y => G y.1) = prob s G := by
  have he : (s ×ˢ t).filter (fun y => G y.1) = (s.filter G) ×ˢ t := by
    ext y; simp; tauto
  rw [prob_count,prob_count,he,card_product,card_product,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ ht.ne']

lemma prob_product (s : Finset α) (t : Finset β) (G : α × β → Prop)
    (_ht : (0:ℝ) < t.card) :
    prob (s ×ˢ t) G = (∑ x ∈ s, prob t (fun y => G (x,y))) / s.card := by
  simp only [prob_sum,Finset.sum_product,card_product,Nat.cast_mul,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev, mul_assoc]

lemma conditional (hs : (0:ℝ) < s.card) (ht : (0:ℝ) < t.card)
    (G : α × β → Prop) (ha : prob s E ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ s, ¬ E x → prob t (fun y => G (x,y)) ≤ b) :
    prob (s ×ˢ t) G ≤ a + b := by
  rw [prob_product _ _ _ ht]
  refine le_trans ?_ (add_le_add ha le_rfl)
  rw [prob_sum]
  calc
    _ ≤ (∑ x ∈ s, ((if E x then (1:ℝ) else 0) + b)) / s.card := by
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) hs.le
      intro x hx
      split_ifs with he
      · exact (prob_le_one _ _).trans (le_add_of_nonneg_right hb)
      · rw [zero_add]
        exact h x hx he
    _ = _ := by rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hs.ne']

end TheoremP.Light
