module

public import TheoremP.LightSaving

@[expose] public section
/-! Integer scale and a concrete form of the final light count. -/
noncomputable section
namespace TheoremP.Light
open Real Finset Classical
set_option exponentiation.threshold 512

variable {n t b : ℕ}

def inner (t n : ℕ) := 2^40*t*n
def ratio (t n : ℕ) : ℝ := 2^65 * (t:ℝ)^2 * n / log (2*t:ℝ)
def outer (t n : ℕ) : ℕ := 64*⌈ratio t n⌉₊

lemma log_large (ht : 6 ≤ t) : 1 ≤ log (2*t:ℝ) := by
  rw [le_log_iff_exp_le (by have := (show (0:ℝ) < t by exact_mod_cast (show 0 < t by omega)); positivity)]
  have ht' : 6 ≤ (t:ℝ) := by exact_mod_cast ht
  linarith [exp_one_lt_three]

theorem outer_bounds (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) :
    2^71*(t:ℝ)^2*n ≤ (outer t n:ℝ)*log (2*t:ℝ) ∧
    (outer t n:ℝ)*log (2*t:ℝ) ≤ 2^72*(t:ℝ)^2*n := by
  have ht' : 6 ≤ (t:ℝ) := by exact_mod_cast ht
  have hn' : 2^260*(t:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hlog : 0 < log (2*t:ℝ) := lt_of_lt_of_le zero_lt_one (log_large ht)
  have hlog' : log (2*t:ℝ) ≤ 2*t := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2*t by positivity)]
  have hn1 : 1 ≤ (n:ℝ) := by nlinarith
  have hpos : 0 ≤ ratio t n := by unfold ratio; positivity
  have hlo := Nat.le_ceil (ratio t n)
  have hhi := Nat.ceil_lt_add_one hpos
  have he : ratio t n * log (2*t:ℝ) = 2^65 * (t:ℝ)^2 * n := by
    unfold ratio
    field_simp
  have h1 : 2*(t:ℝ) ≤ 2^65 * (t:ℝ)^2 * n := by
    nlinarith [mul_le_mul_of_nonneg_left hn1 (show 0 ≤ (t:ℝ)^2 by positivity)]
  unfold outer
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_right hlo hlog.le]
  · linarith [mul_le_mul_of_nonneg_right hhi.le hlog.le]

theorem scale_order (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) :
    1 ≤ n ∧ n ≤ inner t n ∧ inner t n ≤ outer t n := by
  have hn1 : 1 ≤ n := by nlinarith
  refine ⟨hn1,by unfold inner; nlinarith,?_⟩
  have ht' : 6 ≤ (t:ℝ) := by exact_mod_cast ht
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hlog' : log (2*t:ℝ) ≤ 2*t := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2*t by positivity)]
  have hi := (outer_bounds ht hn).1.trans
    (mul_le_mul_of_nonneg_left hlog' (by positivity))
  suffices h : 2^40*(t:ℝ)*n ≤ outer t n by unfold inner; exact_mod_cast h
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2*t by positivity)).mp
  linarith [show 0 < (t:ℝ)^2*n by positivity]

def scale (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) : Scale where
  t := t
  n := n
  m := inner t n
  M := outer t n
  ht := by exact_mod_cast (show 1 ≤ t by omega)
  hn := by exact_mod_cast hn
  hm := by norm_num [inner]
  hM := by
    obtain ⟨h1,h2,h3⟩ := scale_order ht hn
    exact_mod_cast h1.trans (h2.trans h3)
  lo := (outer_bounds ht hn).1
  hi := by
    refine le_trans (le_trans ?_ (outer_bounds ht hn).2) ?_
    · exact le_mul_of_one_le_right (by positivity) (log_large ht)
    · have : (0:ℝ) ≤ (t:ℝ)^2*n := by positivity
      linarith

variable {α β : Type}

lemma board_rate {M : ℕ} (hk : b ≤ n) (hm : n ≤ M) (hp : 0 < n) :
    ((n+b:ℕ):ℝ)/((M+b:ℕ):ℝ) ≤ 2*n/M := by
  have hM : 0 < M := by omega
  have hb : (b:ℝ) ≤ n := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ M by positivity)]

def boardSide (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (X : Finset α) (hX : X.card = outer t n+b) : Sample (scale ht hn) α where
  pop := X
  k := n+b
  hk := by
    obtain ⟨-,h1,h2⟩ := scale_order ht hn
    omega
  rate := by
    obtain ⟨h,h1,h2⟩ := scale_order ht hn
    rw [hX]
    exact board_rate hb (h1.trans h2) h
  size := by
    obtain ⟨-,h1,h2⟩ := scale_order ht hn
    change (X.card:ℝ) ≤ 3*outer t n
    exact_mod_cast (show X.card ≤ 3*outer t n by omega)

/-- Directly over the final free rows and columns of the proposed board.
The weights may be any reals in [0,1]. -/
theorem light_count [DecidableEq α] [DecidableEq β]
    (ht : 6 ≤ t) (hn : 2^260*t^2 ≤ n) (hb : b ≤ n)
    (X : Finset α) (Y : Finset β) (hX : X.card = outer t n+b) (hY : Y.card = outer t n)
    (G : α → β → ℝ)
    (hrange : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ G x y ∧ G x y ≤ 1)
    (hrow : ∀ x ∈ X, (∑ y ∈ Y, G x y) ≤ (inner t n:ℝ))
    (hcol : ∀ y ∈ Y, (∑ x ∈ X, G x y) ≤ (inner t n:ℝ))
    (htot : mass G X Y ≤ 2^12*(t:ℝ)*outer t n) :
    prob (X.powersetCard (n+b) ×ˢ Y.powersetCard n)
      (fun p => (n:ℝ)/2^20 < mass G p.1 p.2) ≤ exp (-4*t:ℝ) := by
  let a := boardSide ht hn hb X hX
  let c := boardSide ht hn (Nat.zero_le n) Y (by simpa using hY)
  have h : LightGraph a c G := ⟨hrange,hrow,hcol,htot⟩
  exact h.saving

end TheoremP.Light
