module
public import ModFrege.Syntax
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace ModFrege
open MvPolynomial Finset Classical

abbrev Poly (p : ℕ) (σ : Type) := MvPolynomial σ (ZMod p)

def litVal {σ : Type} (p : ℕ) (l : Lit σ) : Poly p σ :=
  if l.2 = true then X l.1 else 1-X l.1

def violation {σ : Type} (p : ℕ) (C : Finset (Lit σ)) : Poly p σ :=
  ∏ l ∈ C, (1-litVal p l)

def sub {p : ℕ} {σ ι : Type} (B : ι → Poly p σ) (s : Finset ι) :
    ↥s → Poly p σ := fun i => B i

def modPoly {p : ℕ} [Fact p.Prime] {σ ι : Type}
    (a : ZMod p) (s : Multiset ι) (B : ι → Poly p σ) : Poly p σ :=
  1-((s.map B).sum-C a)^(p-1)

section
variable {p : ℕ} [Fact p.Prime] {σ ι : Type}

def Boolean (f : Poly p σ) : Prop :=
  ∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → eval x f=0 ∨ eval x f=1

lemma bit_iff {z : ZMod p} : z*z=z ↔ z=0 ∨ z=1 := by
  constructor
  · intro h
    have h' : z*(z-1)=0 := by rw [mul_sub,h,mul_one,sub_self]
    rcases mul_eq_zero.mp h' with e|e
    · exact Or.inl e
    · exact Or.inr (sub_eq_zero.mp e)
  · rintro (rfl|rfl) <;> simp

lemma indicator (z : ZMod p) : 1-z^(p-1) = if z=0 then 1 else 0 := by
  by_cases hz : z=0
  · have hp : p-1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    simp [hz,zero_pow hp]
  · simp [hz,ZMod.pow_card_sub_one_eq_one hz]

lemma bool_neg {f : Poly p σ} (hf : Boolean f) : Boolean (1-f) := by
  intro x hx
  rcases hf x hx with e|e <;> simp [e]

lemma bool_factor (f : Poly p σ) : Boolean (1-f^(p-1)) := by
  intro x hx
  simp only [map_sub,map_one,map_pow,indicator]
  by_cases hz : eval x f=0 <;> simp [hz]

lemma bool_prod {s : Finset ι} {f : ι → Poly p σ}
    (h : ∀ i∈s, Boolean (f i)) : Boolean (∏ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Boolean]
  | @insert a s ha ih =>
    have hs := ih (fun i hi => h i (mem_insert_of_mem hi))
    intro x hx
    rw [prod_insert ha,map_mul]
    rcases h a (mem_insert_self a s) x hx with e|e <;>
      rcases hs x hx with f|f <;> simp [e,f]

lemma deg_sub {d : ℕ} {f g : Poly p σ}
    (hf : f.totalDegree≤d) (hg : g.totalDegree≤d) : (f-g).totalDegree≤d :=
  (totalDegree_sub _ _).trans (max_le hf hg)

lemma deg_neg {d : ℕ} {f : Poly p σ} (hf : f.totalDegree≤d) :
    (1-f).totalDegree≤d := deg_sub (by simp) hf

omit [Fact p.Prime] in
lemma deg_mul {d e : ℕ} {f g : Poly p σ}
    (hf : f.totalDegree≤d) (hg : g.totalDegree≤e) :
    (f*g).totalDegree≤d+e :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)

lemma deg_factor {d : ℕ} {f : Poly p σ} (hf : f.totalDegree≤d) :
    (1-f^(p-1)).totalDegree≤(p-1)*d :=
  deg_neg ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hf))

omit [Fact p.Prime] in
private lemma deg_msum (g : ι → Poly p σ) (s : Multiset ι) (d : ℕ)
    (hg : ∀ i∈s, (g i).totalDegree≤d) : (s.map g).sum.totalDegree≤d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (totalDegree_add _ _).trans (max_le
      (hg i (Multiset.mem_cons_self _ _)) (ih (fun j hj => hg j (Multiset.mem_cons_of_mem hj))))

lemma deg_mod {d : ℕ} {g : ι → Poly p σ} {s : Multiset ι} (a : ZMod p)
    (h : ∀ i∈s, (g i).totalDegree≤d) :
    (modPoly a s g).totalDegree≤(p-1)*d :=
  deg_factor (deg_sub (deg_msum g s d h) (by simp))

end

lemma deg_prod {p d : ℕ} {σ ι : Type} {s : Finset ι} {f : ι → Poly p σ}
    (h : ∀ i∈s, (f i).totalDegree≤d) :
    (∏ i∈s, f i).totalDegree≤s.card*d := by
  exact (totalDegree_finsetProd _ _).trans (by
    calc
      _ ≤ ∑ i∈s, d := sum_le_sum h
      _ = s.card*d := by simp)

end ModFrege
