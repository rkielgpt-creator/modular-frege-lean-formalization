module

public import TheoremP.LightBoard

@[expose] public section
/-! Simultaneous intermediate heavy-count and final sparsity estimates. -/
noncomputable section
namespace TheoremP.Light
open Real Finset Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]
variable {t n b : ℕ}
set_option exponentiation.threshold 512

omit [DecidableEq β] in
lemma heavy_one (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (X : Finset α) (hX : X.card = outer t n+b)
    (D : α → ℝ) (hD : ∀ x ∈ X, 0 ≤ D x)
    (hE : (∑ x ∈ X, D x) ≤ 2^12*(t:ℝ)*outer t n) :
    prob (X.powersetCard (inner t n+b))
      (fun U => 2^18*(t:ℝ) ≤ ∑ x ∈ U, mark (D x) (inner t n)) ≤ exp (-4*t:ℝ) := by
  obtain ⟨hn1,hm,hM⟩ := scale_order ht hn
  have hm' : 0 < (inner t n:ℝ) := by exact_mod_cast (show 0 < inner t n by omega)
  have hM' : 0 < (outer t n:ℝ) := by exact_mod_cast (show 0 < outer t n by omega)
  have hk : inner t n + b ≤ X.card := by omega
  have hr : ((inner t n+b:ℕ):ℝ)/X.card ≤ 2*inner t n/outer t n := by
    rw [hX]
    exact board_rate (by omega) hM (by omega)
  have hν : ((inner t n+b:ℕ):ℝ)/X.card * (∑ x ∈ X, mark (D x) (inner t n)) ≤ 2^13*(t:ℝ) := by
    exact (mul_le_mul hr (mark_sum D X hm' hD hE)
      (sum_nonneg fun _ _ => (mark_bounds _ _).1) (by positivity)).trans_eq (by field_simp)
  refine (simple_tail hk (by norm_num : (0:ℝ)<1) _ (fun _ _ => mark_bounds _ _) hν _).trans ?_
  exact exp_le_exp.mpr (by linarith [show (0:ℝ) ≤ t by positivity])

def heavy (m : ℕ) (X : Finset α) (Y : Finset β) (G : α → β → ℝ)
    (U : Finset α) (V : Finset β) :=
  (∑ x ∈ U, mark (∑ y ∈ Y, G x y) m) + (∑ y ∈ V, mark (∑ x ∈ X, G x y) m)

theorem heavy_count (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (X : Finset α) (Y : Finset β) (hX : X.card = outer t n+b) (hY : Y.card = outer t n)
    (G : α → β → ℝ)
    (hrange : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ G x y)
    (htot : mass G X Y ≤ 2^12*(t:ℝ)*outer t n) :
    prob (X.powersetCard (inner t n+b) ×ˢ Y.powersetCard (inner t n))
      (fun p => 2^19*(t:ℝ) ≤ heavy (inner t n) X Y G p.1 p.2) ≤ 2*exp (-4*t:ℝ) := by
  obtain ⟨_,_,hM⟩ := scale_order ht hn
  let T := X.powersetCard (inner t n+b) ×ˢ Y.powersetCard (inner t n)
  let R (U : Finset α) := 2^18*(t:ℝ) ≤ ∑ x ∈ U, mark (∑ y ∈ Y, G x y) (inner t n)
  let C (V : Finset β) := 2^18*(t:ℝ) ≤ ∑ y ∈ V, mark (∑ x ∈ X, G x y) (inner t n)
  have hr : prob T (fun p => R p.1) ≤ exp (-4*t:ℝ) := by
    unfold T
    rw [prob_const _ _ (pop_pos (by omega)) R]
    exact heavy_one ht hn hb X hX (fun x => ∑ y ∈ Y, G x y)
      (fun x hx => sum_nonneg fun y hy => hrange x hx y hy) htot
  have hc : prob T (fun p => C p.2) ≤ exp (-4*t:ℝ) := by
    unfold T
    rw [prob_flip,prob_const _ _ (pop_pos (by omega)) C]
    rw [mass_swap] at htot
    exact heavy_one ht hn (Nat.zero_le n) Y (by simpa using hY) (fun y => ∑ x ∈ X, G x y)
      (fun y hy => sum_nonneg fun x hx => hrange x hx y hy) htot
  rw [two_mul]
  refine le_trans ?_ ((prob_or _ _ _).trans (add_le_add hr hc))
  apply prob_mono
  intro p hp h
  unfold R C
  unfold heavy at h
  by_contra! h'
  linarith

/-- Delete all edges at vertices with degree greater than m. -/
def residual (m : ℕ) (X : Finset α) (Y : Finset β) (G : α → β → ℝ)
    (x : α) (y : β) :=
  if (∑ z ∈ Y, G x z) ≤ m ∧ (∑ z ∈ X, G z y) ≤ m then G x y else 0

theorem residual_count (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (X : Finset α) (Y : Finset β) (hX : X.card = outer t n+b) (hY : Y.card = outer t n)
    (G : α → β → ℝ)
    (hrange : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ G x y ∧ G x y ≤ 1)
    (htot : mass G X Y ≤ 2^12*(t:ℝ)*outer t n) :
    prob (X.powersetCard (n+b) ×ˢ Y.powersetCard n)
      (fun p => (n:ℝ)/2^20 < mass (residual (inner t n) X Y G) p.1 p.2) ≤ exp (-4*t:ℝ) := by
  have hle : ∀ x ∈ X, ∀ y ∈ Y, residual (inner t n) X Y G x y ≤ G x y := by
    intro x hx y hy
    unfold residual
    split
    · exact le_rfl
    · exact (hrange x hx y hy).1
  apply light_count ht hn hb _ _ hX hY
  · intro x hx y hy
    unfold residual
    split
    · exact hrange x hx y hy
    · norm_num
  · intro x hx
    by_cases h : (∑ y ∈ Y, G x y) ≤ (inner t n:ℝ)
    · exact (sum_le_sum fun y hy => hle x hx y hy).trans h
    · simp [residual,h]
  · intro y hy
    by_cases h : (∑ x ∈ X, G x y) ≤ (inner t n:ℝ)
    · exact (sum_le_sum fun x hx => hle x hx y hy).trans h
    · simp [residual,h]
  · exact le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => hle x hx y hy) htot

end TheoremP.Light
