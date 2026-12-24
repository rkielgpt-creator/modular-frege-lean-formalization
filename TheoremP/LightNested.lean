module

public import TheoremP.LightProb
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Nested uniform subsets and selection of an intermediate board

A uniform k-subset of a uniform m-subset is uniform. Apply the product
version and Markov to find an intermediate pair with bounded conditional
light failure probability. No switching estimate is conditioned on lightness.
-/

noncomputable section
namespace TheoremP.Light
open Real Finset Classical

variable {α β : Type}

def avg (s : Finset α) (f : α → ℝ) := (∑ x ∈ s, f x) / s.card

lemma prob_eq_avg (s : Finset α) (E : α → Prop) :
    prob s E = avg s (fun x => if E x then 1 else 0) := prob_sum s E

lemma avg_prod (s : Finset α) (t : Finset β) (G : α × β → ℝ) :
    avg (s ×ˢ t) G = avg s (fun x => avg t (fun y => G (x,y))) := by
  simp only [avg,sum_product,card_product,Nat.cast_mul,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev,mul_assoc]

lemma avg_comm (s : Finset α) (t : Finset β) (G : α → β → ℝ) :
    avg s (fun x => avg t (G x)) = avg t (fun y => avg s (fun x => G x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

lemma markov (s : Finset α) (f : α → ℝ) (h : ∀ x ∈ s, 0 ≤ f x) {u : ℝ} (hu : 0 < u) :
    prob s (fun x => u ≤ f x) ≤ avg s f / u := by
  rw [le_div_iff₀ hu,prob_count,avg,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2 : ∀ x ∈ s.filter (fun x => u ≤ f x),
    u ≤ f x)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => h x hx))

lemma exists_avoid {s : Finset α} {E : α → Prop} (hs : (0:ℝ) < s.card)
    (he : prob s E < 1) : ∃ x ∈ s, ¬ E x := by
  by_contra! h
  have he' : s.filter E = s := filter_true_of_mem h
  rw [prob_count,he',div_self hs.ne'] at he
  exact lt_irrefl _ he

variable [DecidableEq α] {s : Finset α} {k m : ℕ}

lemma sum_nested (s : Finset α) (f : Finset α → ℝ) (h : k ≤ m) :
    (∑ u ∈ s.powersetCard m, ∑ v ∈ u.powersetCard k, f v) =
      ((s.card-k).choose (m-k):ℝ)*(∑ v ∈ s.powersetCard k, f v) := by
  have he (u : Finset α) (hu : u ∈ s.powersetCard m) :
      (∑ v ∈ u.powersetCard k, f v) = ∑ v ∈ s.powersetCard k, if v ⊆ u then f v else 0 := by
    rw [← sum_filter]
    have hu' : (s.powersetCard k).filter (· ⊆ u) = u.powersetCard k := by
      ext v
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun ⟨⟨_,hc⟩,hv⟩ => ⟨hv,hc⟩,
        fun ⟨hv,hc⟩ => ⟨⟨hv.trans (mem_powersetCard.mp hu).1,hc⟩,hv⟩⟩
    rw [hu']
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv,hc⟩ := mem_powersetCard.mp hv
  rw [← sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ hv (hc.le.trans h),hc]

lemma avg_nested (s : Finset α) (f : Finset α → ℝ) (h : k ≤ m) (hm : m ≤ s.card) :
    avg (s.powersetCard m) (fun u => avg (u.powersetCard k) f) = avg (s.powersetCard k) f := by
  have hc : ((s.powersetCard m).card:ℝ) * m.choose k =
      ((s.card-k).choose (m-k):ℝ)*(s.powersetCard k).card := by
    have h0 := sum_nested s (fun _ => 1) h
    have he (u : Finset α) (hu : u ∈ s.powersetCard m) :
        (∑ _ ∈ u.powersetCard k, (1:ℝ)) = m.choose k := by
      simp [(mem_powersetCard.mp hu).2]
    rw [sum_congr rfl he] at h0
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h0
  have he (u : Finset α) (hu : u ∈ s.powersetCard m) :
      avg (u.powersetCard k) f = (∑ v ∈ u.powersetCard k, f v) * (m.choose k:ℝ)⁻¹ := by
    rw [avg,card_powersetCard,(mem_powersetCard.mp hu).2,div_eq_mul_inv]
  rw [avg,sum_congr rfl he,← sum_mul,sum_nested s f h,avg]
  have h1 := pop_pos hm
  have h2 := pop_pos (h.trans hm)
  have h3 : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos h
  field_simp
  linear_combination -(∑ v ∈ s.powersetCard k, f v) * hc

variable [DecidableEq β] {t : Finset β} {l n : ℕ}

lemma prob_nested (s : Finset α) (t : Finset β) (G : Finset α × Finset β → Prop)
    (hk : k ≤ m) (hl : l ≤ n) (hm : m ≤ s.card) (hn : n ≤ t.card) :
    avg (s.powersetCard m ×ˢ t.powersetCard n)
      (fun p => prob (p.1.powersetCard k ×ˢ p.2.powersetCard l) G) =
    prob (s.powersetCard k ×ˢ t.powersetCard l) G := by
  simp only [prob_eq_avg,avg_prod]
  let H (u : Finset α) (v : Finset β) := if G (u,v) then (1:ℝ) else 0
  rw [← avg_nested s (fun u => avg (t.powersetCard l) (H u)) hk hm]
  apply congrArg (avg (s.powersetCard m))
  funext U
  rw [avg_comm (t.powersetCard n) (U.powersetCard k)
    (fun V u => avg (V.powersetCard l) (H u))]
  apply congrArg (avg (U.powersetCard k))
  funext u
  exact avg_nested t (H u) hl hn

theorem select_middle (s : Finset α) (t : Finset β)
    (Bad LightFail : Finset α × Finset β → Prop)
    (hk : k ≤ m) (hl : l ≤ n) (hm : m ≤ s.card) (hn : n ≤ t.card)
    (h : prob (s.powersetCard m ×ˢ t.powersetCard n) Bad +
      2*prob (s.powersetCard k ×ˢ t.powersetCard l) LightFail < 1) :
    ∃ p ∈ s.powersetCard m ×ˢ t.powersetCard n, ¬ Bad p ∧
      prob (p.1.powersetCard k ×ˢ p.2.powersetCard l) LightFail < 1/2 := by
  let S := s.powersetCard m ×ˢ t.powersetCard n
  let f (p : Finset α × Finset β) := prob (p.1.powersetCard k ×ˢ p.2.powersetCard l) LightFail
  have hp : (0:ℝ) < S.card := by
    unfold S
    rw [card_product,Nat.cast_mul]
    exact mul_pos (pop_pos hm) (pop_pos hn)
  have hb : prob S (fun p => 1/2 ≤ f p) ≤ 2*prob (s.powersetCard k ×ˢ t.powersetCard l) LightFail := by
    refine (markov S f (fun p _ => prob_nonneg _ _) (by norm_num : (0:ℝ)<1/2)).trans_eq ?_
    unfold S f
    rw [prob_nested s t _ hk hl hm hn]
    ring
  obtain ⟨p,hp,he⟩ := exists_avoid hp
    (lt_of_le_of_lt ((prob_or _ _ _).trans (add_le_add le_rfl hb)) h)
  exact ⟨p,hp,(not_or.mp he).1,lt_of_not_ge (not_or.mp he).2⟩

end TheoremP.Light
