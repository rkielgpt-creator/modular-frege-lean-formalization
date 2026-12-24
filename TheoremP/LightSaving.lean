module

public import TheoremP.LightPiece

@[expose] public section
/-!
# The light-edge estimate with logarithmic saving

Two independently sampled uniform subsets, the number of edges between
them, and the exact failure probability exp(-4t). This is valid also
for real edge weights in [0,1].
-/
noncomputable section
namespace TheoremP.Light
open Real Finset Classical
variable {α β : Type} {s : Scale}

def mark (x : ℝ) (d : ℝ) : ℝ := if d < x then 1 else 0

lemma mark_bounds (x d : ℝ) : 0 ≤ mark x d ∧ mark x d ≤ 1 := by
  unfold mark
  split <;> norm_num

lemma mark_sum (D : α → ℝ) (a : Finset α) {d u : ℝ} (hd : 0 < d)
    (hD : ∀ x ∈ a, 0 ≤ D x) (hu : (∑ x ∈ a, D x) ≤ u) :
    (∑ x ∈ a, mark (D x) d) ≤ u/d := by
  rw [le_div_iff₀ hd,sum_mul]
  refine le_trans (sum_le_sum ?_) hu
  intro x hx
  unfold mark
  split
  · next h => simpa using h.le
  · simpa using hD x hx

def rowDeg (b : Sample s β) (G : α → β → ℝ) (x : α) :=
  ∑ y ∈ b.pop, G x y

def large (b : Sample s β) (G : α → β → ℝ) (x : α) :=
  mark (rowDeg b G x) (s.m/s.t)

def thin (a : Sample s α) (G : α → β → ℝ) (x : α) (y : β) :=
  if s.m/s.t < (∑ z ∈ a.pop, G z y) then 0 else G x y

namespace LightGraph
variable {a : Sample s α} {b : Sample s β} {G : α → β → ℝ} (h : LightGraph a b G)
include h

lemma thin_bounds {x : α} (hx : x ∈ a.pop) {y : β} (hy : y ∈ b.pop) :
    0 ≤ thin a G x y ∧ thin a G x y ≤ G x y := by
  unfold thin
  split <;> simp [(h.bounds x hx y hy).1]

lemma thin_ok : LightGraph a b (thin a G) := by
  constructor
  · exact fun x hx y hy =>
      ⟨(h.thin_bounds hx hy).1, (h.thin_bounds hx hy).2.trans (h.bounds x hx y hy).2⟩
  · exact fun x hx => le_trans
      (sum_le_sum fun y hy => (h.thin_bounds hx hy).2) (h.row x hx)
  · exact fun y hy => le_trans
      (sum_le_sum fun x hx => (h.thin_bounds hx hy).2) (h.col y hy)
  · exact le_trans (sum_le_sum fun x hx =>
      sum_le_sum fun y hy => (h.thin_bounds hx hy).2) h.total

lemma thin_small : ∀ y ∈ b.pop, (∑ x ∈ a.pop, thin a G x y) ≤ s.m/s.t := by
  intro y hy
  by_cases e : s.m/s.t < ∑ x ∈ a.pop, G x y
  · simp [thin,e,div_nonneg s.mpos.le s.tpos.le]
  · exact (sum_le_sum fun x hx => (h.thin_bounds hx hy).2).trans (le_of_not_gt e)

lemma large_tail [DecidableEq α] :
    prob a.space (fun U => 8*s.t ≤ ∑ x ∈ U, large b G x) ≤ exp (-7*s.t) := by
  have he := mark_sum (rowDeg b G) a.pop (div_pos s.mpos s.tpos) h.row_nn h.total
  have hν := a.mean_le he (div_nonneg s.Epos.le (div_pos s.mpos s.tpos).le)
  refine (simple_tail a.hk (by norm_num : (0:ℝ)<1) (large b G)
    (fun _ _ => mark_bounds _ _) (hν.trans s.mean_large) (8*s.t)).trans ?_
  exact exp_le_exp.mpr (by linarith [s.ht])

lemma point_split (x : α) (hx : x ∈ a.pop) (y : β) (hy : y ∈ b.pop) :
    G x y ≤ large b G x * large a (fun y x => G x y) y +
      thin a G x y + thin b (fun y x => G x y) y x := by
  have hxy := h.bounds x hx y hy
  unfold thin large mark rowDeg
  split_ifs <;> linarith

lemma mass_split (U : Finset α) (V : Finset β) (hu : U ∈ a.space) (hv : V ∈ b.space) :
    mass G U V ≤ (∑ x ∈ U, large b G x) * (∑ y ∈ V, large a (fun y x => G x y) y) +
      mass (thin a G) U V + mass (thin b (fun y x => G x y)) V U := by
  rw [mass_swap (thin b _)]
  unfold mass
  rw [sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x hx => sum_le_sum fun y hy =>
    h.point_split x (a.sub hu hx) y (b.sub hv hy)

theorem saving [DecidableEq α] [DecidableEq β] :
    prob (a.space ×ˢ b.space) (fun p => s.n/2^20 < mass G p.1 p.2) ≤ exp (-4*s.t) := by
  let T := a.space ×ˢ b.space
  let R (p : Finset α × Finset β) := 8*s.t ≤ ∑ x ∈ p.1, large b G x
  let C (p : Finset α × Finset β) := 8*s.t ≤ ∑ y ∈ p.2, large a (fun y x => G x y) y
  let X (p : Finset α × Finset β) := s.cut ≤ mass (thin a G) p.1 p.2
  let Y (p : Finset α × Finset β) := s.cut ≤ mass (thin b (fun y x => G x y)) p.2 p.1
  have hr : prob T R ≤ exp (-7*s.t) := by
    unfold T R
    rw [prob_const a.space b.space b.pos (fun U => 8*s.t ≤ ∑ x ∈ U, large b G x)]
    exact h.large_tail
  have hc : prob T C ≤ exp (-7*s.t) := by
    unfold T C
    rw [prob_flip,prob_const b.space a.space a.pos (fun V => 8*s.t ≤ ∑ y ∈ V, large a (fun y x => G x y) y)]
    exact h.transpose.large_tail
  have hx : prob T X ≤ exp (-32*s.t)+exp (-8*s.t)+exp (-8*s.t) :=
    h.thin_ok.piece h.thin_small
  have hy : prob T Y ≤ exp (-32*s.t)+exp (-8*s.t)+exp (-8*s.t) := by
    unfold T Y
    rw [prob_flip]
    exact h.transpose.thin_ok.piece h.transpose.thin_small
  have hm : prob T (fun p => s.n/2^20 < mass G p.1 p.2) ≤
      prob T (fun p => (R p ∨ C p) ∨ (X p ∨ Y p)) := by
    apply prob_mono
    rintro ⟨U,V⟩ huv hmass
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    by_contra hbad
    simp only [R,C,X,Y] at hbad
    push Not at hbad
    have hn : 0 ≤ ∑ y ∈ V, large a (fun y x => G x y) y :=
      sum_nonneg fun _ _ => (mark_bounds _ _).1
    have hm' := (mul_le_mul hbad.1.1.le hbad.1.2.le hn (by linarith [s.ht])).trans s.large_edges
    have hu' := h.mass_split U V hu hv
    have h₁ := hbad.2.1
    have h₂ := hbad.2.2
    unfold Scale.cut at hm' h₁ h₂
    linarith only [hmass,hm',hu',h₁,h₂,s.npos]
  have hp := hm.trans ((prob_or _ _ _).trans
    (add_le_add ((prob_or _ _ _).trans (add_le_add hr hc))
      ((prob_or _ _ _).trans (add_le_add hx hy))))
  exact hp.trans (by linarith only [s.tails])

end LightGraph
end TheoremP.Light
