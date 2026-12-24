module
public import ModFrege.Arithmetic
public import ModFrege.Polynomial
public import RankApprox.Core

@[expose] public section
noncomputable section
namespace ModFrege
open RankApprox MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {σ ι V : Type}
  [AddCommGroup V] [Module (ZMod p) V] {D : ℕ} {U : Submodule (ZMod p) V}

/-- The selected evaluation vector belongs to the designated subspace and is nonzero. -/
structure State (A : Action σ U D) where
  ξ : V
  mem : ξ ∈ U
  ne : ξ ≠ 0

variable {A : Action σ U D}

/-- A polynomial kills the selected vector. -/
def Kill (S : State A) (z : Poly p σ) : Prop := A.ev z S.ξ=0

namespace Kill
variable {S : State A} {f g : Poly p σ}
theorem add (hf : Kill S f) (hg : Kill S g) : Kill S (f+g) := by
  unfold Kill at *
  rw [map_add, LinearMap.add_apply,hf,hg,add_zero]

theorem sub (hf : Kill S f) (hg : Kill S g) : Kill S (f-g) := by
  unfold Kill at *
  rw [map_sub, LinearMap.sub_apply,hf,hg,sub_self]

theorem zero (S : State A) : Kill S 0 := by simp [Kill]

theorem left (hf : Kill S f) (g : Poly p σ)
    (h : g.totalDegree+f.totalDegree≤D) : Kill S (g*f) := by
  unfold Kill at *
  rw [A.mul _ _ h _ S.mem,hf,map_zero]

theorem right (hf : Kill S f) (g : Poly p σ)
    (h : f.totalDegree+g.totalDegree≤D) : Kill S (f*g) := by
  rw [mul_comm]
  exact hf.left g (by omega)

theorem sum {I : Type} {s : Finset I} {f : I → Poly p σ}
    (h : ∀ i∈s, Kill S (f i)) : Kill S (∑ i∈s, f i) := by
  unfold Kill at *
  rw [map_sum,LinearMap.sum_apply]
  exact sum_eq_zero h

theorem cube {f : Poly p σ} (hf : f.totalDegree≤D)
    (h : ∀ x : σ → ZMod p, (∀ i, x i*x i=x i) → eval x f=0) : Kill S f :=
  A.cube f hf h _ S.mem

theorem via {x y : Poly p σ} (h : Kill S (x*y)) (h' : Kill S (x*(1-y))) : Kill S x := by
  have hs := h.add h'
  convert hs using 1
  ring

theorem one_not (S : State A) : ¬ Kill S 1 := by
  intro h
  unfold Kill at h
  rw [A.one] at h
  exact S.ne (by simpa using h)
end Kill

/-- Multiplying by the complement of each killed child leaves a polynomial
unchanged on the selected vector. Derived by expanding one factor at a time. -/
lemma kill_product {S : State A} {I : Type} {s : Finset I} {g : I → Poly p σ}
    {z : Poly p σ} {a b : ℕ}
    (h : ∀ i∈s, Kill S (z*g i)) (hz : z.totalDegree≤a)
    (hg : ∀ i∈s, (g i).totalDegree≤b) (room : a+s.card*b≤D) :
    Kill S (z*(1-∏ i∈s, (1-g i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Kill]
  | @insert i s hi ih =>
    have hcard : a+s.card*b+b≤D := by
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul] at room
      omega
    have child := h i (Finset.mem_insert_self i s)
    have hrest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (by omega)
    have hP : (∏ j∈s, (1-g j)).totalDegree≤s.card*b :=
      deg_prod (fun j hj => deg_neg (hg j (Finset.mem_insert_of_mem hj)))
    have hchild : (z*g i).totalDegree≤a+b :=
      deg_mul hz (hg i (Finset.mem_insert_self i s))
    have term := child.left (∏ j∈s, (1-g j)) (by omega)
    rw [Finset.prod_insert hi]
    convert hrest.add term using 1
    ring

/- Degree of a linear probe with arbitrary scalar coefficients. -/
omit [Fact p.Prime] in
lemma deg_mix {a : ℕ} [Fintype ι] {g : ι → Poly p σ}
    (c : ι → ZMod p) (hg : ∀ i, (g i).totalDegree≤a) :
    (mix g c).totalDegree≤a := by
  unfold mix
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using hg i)

lemma deg_approx {t a : ℕ} [Fintype ι] {g : ι → Poly p σ}
    (c : Fin t → ι → ZMod p) (hg : ∀ i, (g i).totalDegree≤a) :
    (approx g c).totalDegree≤rate p t*a := by
  unfold approx
  have h := deg_prod (s:=univ) (d:=(p-1)*a) (f:=fun i : Fin t => 1-(mix g (c i))^(p-1))
    (fun i _ => deg_factor (deg_mix (c i) hg))
  simpa [rate,Nat.mul_assoc] using h

end ModFrege
