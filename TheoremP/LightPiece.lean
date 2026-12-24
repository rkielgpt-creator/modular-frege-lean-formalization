module

public import TheoremP.LightScale

@[expose] public section
/-!
# Sparse pieces under independent fixed-size restrictions
The columns of the piece have degree at most m/t and the rows at most m.
No conditioning on an intermediate restriction is used.
-/
noncomputable section
namespace TheoremP.Light
open Real Finset Classical

variable {α β : Type} {s : Scale}

structure Sample (s : Scale) (α : Type) where
  pop : Finset α
  k : ℕ
  hk : k ≤ pop.card
  rate : (k:ℝ)/pop.card ≤ s.q
  size : (pop.card:ℝ) ≤ 3*s.M

namespace Sample
variable (a : Sample s α)
def space := a.pop.powersetCard a.k
lemma pos : (0:ℝ) < a.space.card := pop_pos a.hk
lemma sub {u : Finset α} (hu : u ∈ a.space) : u ⊆ a.pop := (mem_powersetCard.mp hu).1
lemma mean_le {d : ℝ} {f : α → ℝ} (h : (∑ x ∈ a.pop, f x) ≤ d) (hd : 0 ≤ d) :
    ((a.k:ℝ)/a.pop.card) * (∑ x ∈ a.pop, f x) ≤ s.q*d :=
  (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_le_mul_of_nonneg_right a.rate hd)
end Sample

def mass (G : α → β → ℝ) (U : Finset α) (V : Finset β) :=
  ∑ x ∈ U, ∑ y ∈ V, G x y

lemma mass_swap (G : α → β → ℝ) (U : Finset α) (V : Finset β) :
    mass G U V = mass (fun y x => G x y) V U := Finset.sum_comm

structure LightGraph (a : Sample s α) (b : Sample s β) (G : α → β → ℝ) : Prop where
  bounds : ∀ x ∈ a.pop, ∀ y ∈ b.pop, 0 ≤ G x y ∧ G x y ≤ 1
  row : ∀ x ∈ a.pop, (∑ y ∈ b.pop, G x y) ≤ s.m
  col : ∀ y ∈ b.pop, (∑ x ∈ a.pop, G x y) ≤ s.m
  total : mass G a.pop b.pop ≤ s.E

namespace LightGraph
variable {a : Sample s α} {b : Sample s β} {G : α → β → ℝ} (h : LightGraph a b G)
include h

lemma row_nn (x : α) (hx : x ∈ a.pop) : 0 ≤ ∑ y ∈ b.pop, G x y :=
  sum_nonneg fun y hy => (h.bounds x hx y hy).1

lemma transpose : LightGraph b a (fun y x => G x y) :=
  ⟨fun y hy x hx => h.bounds x hx y hy,h.col,h.row,(mass_swap G _ _).symm.le.trans h.total⟩

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
lemma first_degree :
    prob a.space (fun U => s.u ≤ mass G U b.pop) ≤ exp (-32*s.t) := by
  have hw : ∀ x ∈ a.pop, 0 ≤ (∑ y ∈ b.pop, G x y) ∧ (∑ y ∈ b.pop, G x y) ≤ s.m :=
    fun x hx => ⟨h.row_nn x hx,h.row x hx⟩
  exact (chernoff a.hk s.mpos s.epos.le _ hw (a.mean_le h.total s.Epos.le) s.u).trans
    (exp_le_exp.mpr s.tilted)

omit [DecidableEq β] in
lemma max_degree (hsmall : ∀ y ∈ b.pop, (∑ x ∈ a.pop, G x y) ≤ s.m/s.t) :
    prob a.space (fun U => ∃ y ∈ b.pop, s.A ≤ ∑ x ∈ U, G x y) ≤ exp (-8*s.t) := by
  refine (prob_union a.space b.pop (fun y U => s.A ≤ ∑ x ∈ U, G x y)).trans ?_
  have hM : 0 < 3*s.M := mul_pos (by norm_num) s.Mpos
  calc
    _ ≤ ∑ _ ∈ b.pop, exp (-8*s.t-log (3*s.M)) := by
      refine sum_le_sum fun y hy => ?_
      have hw : ∀ x ∈ a.pop, 0 ≤ G x y ∧ G x y ≤ 1 := fun x hx => h.bounds x hx y hy
      refine (simple_tail a.hk (by norm_num : (0:ℝ)<1) _ hw
        (a.mean_le (hsmall y hy) (div_nonneg s.mpos.le s.tpos.le)) s.A).trans ?_
      rw [div_one]
      exact exp_le_exp.mpr s.cap
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,exp_sub,exp_log hM]
      exact (mul_le_mul_of_nonneg_right b.size (by positivity)).trans_eq
        (mul_div_cancel₀ _ hM.ne')

omit [DecidableEq α] in
lemma second_degree (U : Finset α) (hU : U ∈ a.space) (h₁ : mass G U b.pop ≤ s.u)
    (h₂ : ∀ y ∈ b.pop, (∑ x ∈ U, G x y) ≤ s.A) :
    prob b.space (fun V => s.cut ≤ mass G U V) ≤ exp (-8*s.t) := by
  have hw : ∀ y ∈ b.pop, 0 ≤ (∑ x ∈ U, G x y) ∧ (∑ x ∈ U, G x y) ≤ s.A :=
    fun y hy => ⟨sum_nonneg fun x hx => (h.bounds x (a.sub hU hx) y hy).1,h₂ y hy⟩
  rw [mass_swap] at h₁
  simp_rw [mass_swap G U]
  exact (simple_tail b.hk s.Apos _ hw (b.mean_le h₁ s.upos.le) s.cut).trans
    (exp_le_exp.mpr s.final_tail)

theorem piece (hsmall : ∀ y ∈ b.pop, (∑ x ∈ a.pop, G x y) ≤ s.m/s.t) :
    prob (a.space ×ˢ b.space) (fun p => s.cut ≤ mass G p.1 p.2) ≤
      exp (-32*s.t)+exp (-8*s.t)+exp (-8*s.t) := by
  have hbad := (prob_or _ _ _).trans (add_le_add h.first_degree (h.max_degree hsmall))
  apply conditional a.pos b.pos _ hbad (exp_pos _).le
  intro U hU hu
  push Not at hu
  exact h.second_degree U hU hu.1.le (fun y hy => (hu.2 y hy).le)

end LightGraph
end TheoremP.Light
