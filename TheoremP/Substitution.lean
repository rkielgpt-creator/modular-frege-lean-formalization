module

public import TheoremP.PropW
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Theorem C: evaluations pull back along low-degree substitutions
(notes `lines/L5-ac0p-frege/SUBSTITUTION.md` §1)

A *Definition W evaluation* of a CNF `F` through degree `D` is, in Xiao's formalism,
a degree-`D` `Action` (`RankApprox.Action`, Xiao's Definition 3.1) on a space `V` with a
subspace `U`, `dim V ≤ 2 dim U`, satisfying Proposition W's hypothesis `SatisfiesW` (narrow
clauses killed on `U`, wide positive clauses totally summed).  This is `WEval F D`, and
`WEval.lower` is Proposition W.

**Theorem C** (`WEval.pullback`).  Let `s` send every variable `y` of `F′` to a polynomial
`s y` of degree `≤ k` in the variables of `F`, such that every `s y² − s y` is *`e`-robustly
killed* (`RKill`: `h · (s y² − s y)` is killed on `U` whenever `deg h + e ≤ D`; by Lemma 0
this holds when `s y² − s y` has a degree-`e` polynomial-calculus derivation from the axioms
of `F`), and such that the substituted axioms of `F′` are killed on `U`.  Then
`ev′ g = ev (g ∘ s)` is a Definition W evaluation of `F′` through any `D′` with
`k D′ ≤ D` and `k (D′ − 2) + e ≤ D`, in particular `D′ = ⌊(D − e)/k⌋ + 2` when `2k ≤ e`.
Same `V`, same `U`.

**Restatement.**  In the notes, (E2) (commuting operators) is a separate axiom and the
proof checks it for the new operators.  Xiao's `Action` has (E2) built into its `cube`
axiom (every polynomial of degree `≤ D` vanishing on the Boolean cube is killed on `U`), so
here the work moves to `cube`: a polynomial `a` vanishing on the cube has multilinear
reduction `0` (Combinatorial Nullstellensatz, Mathlib), and `s(a) − s(ml a)` is killed by
telescoping each monomial through the `s y² − s y`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module

/-- A Definition W evaluation of the CNF `F` through degree `D`. -/
structure WEval (p : ℕ) [Fact p.Prime] {σ : Type} (F : CNF σ) (D : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (ZMod p) V]
  [fd : FiniteDimensional (ZMod p) V]
  U : Submodule (ZMod p) V
  A : Action σ U D
  nonzero : U ≠ ⊥
  dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U
  sat : SatisfiesW A F

attribute [instance] WEval.acg WEval.mod WEval.fd

namespace Subst

variable {p : ℕ} [Fact p.Prime] {σ σ' : Type} {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V} {D : ℕ}

/-- `g` is killed on `U`. -/
def Killed (A : Action σ U D) (g : MvPolynomial σ (ZMod p)) : Prop := ∀ v ∈ U, A.ev g v = 0

/-- `g` is `e`-robustly killed: `h g` is killed on `U` whenever `deg h + e ≤ D`. -/
def RKill (A : Action σ U D) (e : ℕ) (g : MvPolynomial σ (ZMod p)) : Prop :=
  ∀ h : MvPolynomial σ (ZMod p), h.totalDegree + e ≤ D → Killed A (h * g)

variable {A : Action σ U D}

lemma Killed.add {g g' : MvPolynomial σ (ZMod p)} (h : Killed A g) (h' : Killed A g') :
    Killed A (g + g') := fun v hv => by rw [map_add, LinearMap.add_apply, h v hv, h' v hv,
      add_zero]

lemma Killed.smul {g : MvPolynomial σ (ZMod p)} (h : Killed A g) (c : ZMod p) :
    Killed A (c • g) := fun v hv => by rw [map_smul, LinearMap.smul_apply, h v hv, smul_zero]

lemma Killed.sum {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ (ZMod p)}
    (h : ∀ i ∈ s, Killed A (g i)) : Killed A (∑ i ∈ s, g i) := fun v hv => by
  rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun i hi => h i hi v hv

lemma killed_zero : Killed A (0 : MvPolynomial σ (ZMod p)) := fun v _ => by simp

/-- **Lemma 0 (N1′).**  A killed polynomial of degree `≤ e` is `e`-robustly killed. -/
lemma RKill.of_killed {e : ℕ} {g : MvPolynomial σ (ZMod p)} (hg : Killed A g)
    (hdeg : g.totalDegree ≤ e) : RKill A e g := by
  intro h hh v hv
  rw [A.mul h g (by omega) v hv, hg v hv, map_zero]

/-- A polynomial of degree `≤ e` vanishing on the Boolean cube is `e`-robustly killed. -/
lemma RKill.of_cube {e : ℕ} {g : MvPolynomial σ (ZMod p)} (hdeg : g.totalDegree ≤ e)
    (hz : ∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → eval x g = 0) : RKill A e g := by
  intro h hh v hv
  refine A.cube _ ((totalDegree_mul _ _).trans (by omega)) (fun x hx => ?_) v hv
  rw [eval_mul, hz x hx, mul_zero]

lemma RKill.add {e : ℕ} {g g' : MvPolynomial σ (ZMod p)} (h : RKill A e g) (h' : RKill A e g') :
    RKill A e (g + g') := fun q hq => by rw [mul_add]; exact (h q hq).add (h' q hq)

lemma RKill.smul {e : ℕ} {g : MvPolynomial σ (ZMod p)} (h : RKill A e g) (c : ZMod p) :
    RKill A e (c • g) := fun q hq => by rw [mul_smul_comm]; exact (h q hq).smul c

lemma RKill.mul_left {e e' : ℕ} {g q : MvPolynomial σ (ZMod p)} (h : RKill A e g)
    (hq : q.totalDegree + e ≤ e') : RKill A e' (q * g) := fun r hr => by
  rw [← mul_assoc]; have := totalDegree_mul r q; exact h _ (by omega)

/-! ### Degrees under substitution -/

variable {k : ℕ}

lemma totalDegree_prod_pow (s : σ' → MvPolynomial σ (ZMod p))
    (hs : ∀ y, (s y).totalDegree ≤ k) (m : σ' →₀ ℕ) :
    (∏ i ∈ m.support, s i ^ m i).totalDegree ≤ k * m.sum (fun _ n => n) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  rw [mul_comm k]; exact Nat.mul_le_mul_left _ (hs i)

lemma totalDegree_bind₁_le (s : σ' → MvPolynomial σ (ZMod p))
    (hs : ∀ y, (s y).totalDegree ≤ k) (a : MvPolynomial σ' (ZMod p)) :
    (bind₁ s a).totalDegree ≤ k * a.totalDegree := by
  conv_lhs => rw [a.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_prod_pow s hs m).trans (Nat.mul_le_mul_left _ (le_totalDegree hm))

/-! ### Telescoping a monomial -/

lemma pow_sub_self (x : MvPolynomial σ (ZMod p)) {b : ℕ} (hb : 1 ≤ b) :
    x ^ b - x = (∑ t ∈ range (b - 1), x ^ t) * (x ^ 2 - x) := by
  have h := geom_sum_mul x (b - 1)
  have : x ^ 2 - x = (x - 1) * x := by ring
  rw [this, ← mul_assoc, h, sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hb]

/-- `h · (∏ s_i^{m_i} − ∏_{i ∈ supp m} s_i)` is killed when `deg h + k|m| ≤ D − e + 2k`. -/
theorem killed_telescope (s : σ' → MvPolynomial σ (ZMod p)) (hs : ∀ y, (s y).totalDegree ≤ k)
    {e : ℕ} (he : e ≤ D) (hbool : ∀ y, RKill A e (s y ^ 2 - s y)) (m : σ' →₀ ℕ) :
    ∀ h : MvPolynomial σ (ZMod p), h.totalDegree + k * m.sum (fun _ n => n) ≤ D - e + 2 * k →
      Killed A (h * ((∏ i ∈ m.support, s i ^ m i) - ∏ i ∈ m.support, s i)) := by
  induction m using Finsupp.induction with
  | zero => intro h _; simp [killed_zero]
  | single_add a b f ha hb ih =>
    intro h hh
    have hsupp : (Finsupp.single a b + f).support = insert a f.support := by
      rw [Finsupp.support_add_eq, Finsupp.support_single_ne_zero _ hb]
      · rfl
      · rw [Finsupp.support_single_ne_zero _ hb]; exact Finset.disjoint_singleton_left.mpr ha
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
    have hval : ∀ i ∈ f.support, s i ^ ((Finsupp.single a b) i + f i) = s i ^ f i := by
      intro i hi
      rw [Finsupp.single_apply, if_neg (fun h : a = i => ha (h ▸ hi)), zero_add]
    have hsum : (Finsupp.single a b + f).sum (fun _ n => n) = b + f.sum (fun _ n => n) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hsupp, prod_insert ha, prod_insert ha]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero]
    rw [prod_congr rfl hval]
    set P := ∏ i ∈ f.support, s i ^ f i
    set P' := ∏ i ∈ f.support, s i
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    have hP : P.totalDegree ≤ k * f.sum (fun _ n => n) := totalDegree_prod_pow s hs f
    rw [hsum] at hh
    have split : h * (s a ^ b * P - s a * P') =
        (h * P * ∑ t ∈ range (b - 1), s a ^ t) * (s a ^ 2 - s a) +
          (h * s a) * (P - P') := by
      have := pow_sub_self (s a) hb1
      linear_combination (h * P) * this
    rw [split]
    refine Killed.add ?_ (ih (h * s a) ?_)
    · by_cases hb2 : b = 1
      · subst hb2; simp [killed_zero]
      · refine hbool a _ ?_
        have hG : (∑ t ∈ range (b - 1), s a ^ t).totalDegree ≤ k * (b - 2) := by
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
          refine (totalDegree_pow _ _).trans ?_
          have := mem_range.mp ht
          calc t * (s a).totalDegree ≤ t * k := Nat.mul_le_mul_left _ (hs a)
            _ ≤ k * (b - 2) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have h1 := totalDegree_mul (h * P) (∑ t ∈ range (b - 1), s a ^ t)
        have h2 := totalDegree_mul h P
        have : k * (b - 2) + 2 * k = k * b := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        have : k * (b + f.sum (fun _ n => n)) = k * b + k * f.sum (fun _ n => n) := mul_add _ _ _
        omega
    · have h1 := totalDegree_mul h (s a)
      have h2 := hs a
      have : k * (b + f.sum (fun _ n => n)) = k * b + k * f.sum (fun _ n => n) := mul_add _ _ _
      have : k ≤ k * b := Nat.le_mul_of_pos_right _ hb1
      omega

/-! ### The multilinear reduction -/

/-- `ml a`: every monomial `x^m` replaced by `∏_{i ∈ supp m} x_i`. -/
def ml (a : MvPolynomial σ' (ZMod p)) : MvPolynomial σ' (ZMod p) :=
  ∑ m ∈ a.support, C (a.coeff m) * ∏ i ∈ m.support, X i

lemma degreeOf_ml_le (a : MvPolynomial σ' (ZMod p)) (j : σ') : (ml a).degreeOf j ≤ 1 := by
  unfold ml
  refine Finset.sum_induction _ (fun q : MvPolynomial σ' (ZMod p) => q.degreeOf j ≤ 1) (fun q r hq hr =>
    (degreeOf_add_le _ _ _).trans (max_le hq hr)) (by rw [degreeOf_zero]; omega) ?_
  intro m _
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]; split_ifs <;> omega

lemma pow_succ_of_idem {x : ZMod p} (hx : x * x = x) : ∀ n : ℕ, x ^ (n + 1) = x
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ_of_idem hx n, hx]

lemma eval_ml (a : MvPolynomial σ' (ZMod p)) (x : σ' → ZMod p) (hx : ∀ i, x i * x i = x i) :
    eval x (ml a) = eval x a := by
  conv_rhs => rw [a.as_sum]
  rw [ml, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [eval_monomial, map_mul, eval_C, map_prod]
  congr 1
  rw [Finsupp.prod]
  refine prod_congr rfl fun i hi => ?_
  rw [eval_X]
  have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨n, hn⟩ : ∃ n, m i = n + 1 := ⟨m i - 1, by omega⟩
  rw [hn, pow_succ_of_idem (hx i)]

lemma ml_eq_zero [Finite σ'] (a : MvPolynomial σ' (ZMod p))
    (ha : ∀ x : σ' → ZMod p, (∀ i, x i * x i = x i) → eval x a = 0) : ml a = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset (ml a) (fun _ => {0, 1}) (fun i => ?_) ?_
  · have := degreeOf_ml_le a i
    have h2 : ({0, 1} : Finset (ZMod p)).card = 2 := by
      rw [card_pair]; exact zero_ne_one
    omega
  · intro x hx
    have hb : ∀ i, x i * x i = x i := by
      intro i; rcases mem_insert.mp (hx i) with h | h
      · rw [h, mul_zero]
      · rw [mem_singleton.mp h, mul_one]
    rw [eval_ml a x hb]; exact ha x hb

lemma bind₁_sub_ml (s : σ' → MvPolynomial σ (ZMod p)) (a : MvPolynomial σ' (ZMod p)) :
    bind₁ s a - bind₁ s (ml a) =
      ∑ m ∈ a.support, C (a.coeff m) * ((∏ i ∈ m.support, s i ^ m i) - ∏ i ∈ m.support, s i) := by
  have ha : bind₁ s a = ∑ m ∈ a.support, bind₁ s (monomial m (a.coeff m)) := by
    conv_lhs => rw [a.as_sum]
    rw [map_sum]
  rw [ha, ml, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [bind₁_monomial, map_mul, bind₁_C_right, map_prod]
  simp only [bind₁_X_right]
  ring

/-! ### Theorem C -/

/-- **Theorem C, the action.**  `ev′ g = ev (g ∘ s)` is a degree-`D′` action. -/
def pullAction [Finite σ'] (A : Action σ U D) (s : σ' → MvPolynomial σ (ZMod p))
    (hs : ∀ y, (s y).totalDegree ≤ k) {e : ℕ} (he : e ≤ D)
    (hbool : ∀ y, RKill A e (s y ^ 2 - s y)) {D' : ℕ} (hD1 : k * D' ≤ D)
    (hD2 : k * (D' - 2) + e ≤ D) : Action σ' U D' where
  ev := A.ev.comp (bind₁ s).toLinearMap
  one := by simp [A.one]
  mul := by
    intro a b hab v hv
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    refine A.mul _ _ ?_ v hv
    have := totalDegree_bind₁_le s hs a
    have := totalDegree_bind₁_le s hs b
    have : k * (a.totalDegree + b.totalDegree) ≤ k * D' := Nat.mul_le_mul_left _ hab
    rw [mul_add] at this
    omega
  cube := by
    intro a ha hz v hv
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hsplit := bind₁_sub_ml s a
    rw [ml_eq_zero a hz, map_zero, sub_zero] at hsplit
    rw [hsplit]
    refine Killed.sum _ (fun m hm => killed_telescope s hs he hbool m _ ?_) v hv
    rw [totalDegree_C, zero_add]
    have := Nat.mul_le_mul_left k ((le_totalDegree hm).trans ha)
    have : k * D' ≤ k * (D' - 2) + 2 * k := by
      rw [mul_comm 2 k, ← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega

@[simp] lemma pullAction_ev [Finite σ'] (A : Action σ U D) (s : σ' → MvPolynomial σ (ZMod p))
    (hs : ∀ y, (s y).totalDegree ≤ k) {e : ℕ} (he : e ≤ D)
    (hbool : ∀ y, RKill A e (s y ^ 2 - s y)) {D' : ℕ} (hD1 : k * D' ≤ D)
    (hD2 : k * (D' - 2) + e ≤ D) (g : MvPolynomial σ' (ZMod p)) :
    (pullAction A s hs he hbool hD1 hD2).ev g = A.ev (bind₁ s g) := rfl

end Subst

open Subst

/-- **Theorem C** (SUBSTITUTION.md §1).  Evaluations pull back along a substitution `s` of
degree `≤ k` whose squares are `e`-robustly Boolean and whose substituted axioms of `F′` are
killed: the same `V` and `U` evaluate `F′` through every `D′` with `k D′ ≤ D` and
`k (D′ − 2) + e ≤ D`. -/
def WEval.pullback {p : ℕ} [Fact p.Prime] {σ σ' : Type} [Finite σ'] {F : CNF σ} {D : ℕ}
    (E : WEval p F D) {F' : CNF σ'} (s : σ' → MvPolynomial σ (ZMod p)) {k e D' : ℕ}
    (hs : ∀ y, (s y).totalDegree ≤ k) (he : e ≤ D)
    (hbool : ∀ y, RKill E.A e (s y ^ 2 - s y)) (hD1 : k * D' ≤ D)
    (hD2 : k * (D' - 2) + e ≤ D)
    (hsat : ∀ C ∈ F', (C.card ≤ 3 ∧ Killed E.A (bind₁ s (violation p C))) ∨
      ∃ T : Finset σ', C = posClause T ∧ Killed E.A (bind₁ s ((∑ x ∈ T, X x) - 1))) :
    WEval p F' D' where
  V := E.V
  U := E.U
  A := pullAction E.A s hs he hbool hD1 hD2
  nonzero := E.nonzero
  dim := E.dim
  sat := hsat

/-- Theorem C with `D′ = ⌊(D − e)/k⌋ + 2` (the notes' form), for `2k ≤ e ≤ D`. -/
def WEval.pullback' {p : ℕ} [Fact p.Prime] {σ σ' : Type} [Finite σ'] {F : CNF σ} {D : ℕ}
    (E : WEval p F D) {F' : CNF σ'} (s : σ' → MvPolynomial σ (ZMod p)) {k e : ℕ}
    (hs : ∀ y, (s y).totalDegree ≤ k) (he : e ≤ D) (hke : 2 * k ≤ e)
    (hbool : ∀ y, RKill E.A e (s y ^ 2 - s y))
    (hsat : ∀ C ∈ F', (C.card ≤ 3 ∧ Killed E.A (bind₁ s (violation p C))) ∨
      ∃ T : Finset σ', C = posClause T ∧ Killed E.A (bind₁ s ((∑ x ∈ T, X x) - 1))) :
    WEval p F' ((D - e) / k + 2) :=
  E.pullback s hs he hbool
    (by
      have := Nat.div_mul_le_self (D - e) k
      rw [mul_add, mul_comm k ((D - e) / k)]; omega)
    (by
      rw [Nat.add_sub_cancel, mul_comm]
      have := Nat.div_mul_le_self (D - e) k; omega)
    hsat

-- Legacy alternate theorem omitted from the endpoint-specific independent port.






namespace Subst
variable {p : ℕ} [Fact p.Prime] {σ : Type} {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V} {D : ℕ} {A : Action σ U D}

lemma rkill_zero (e : ℕ) : RKill A e (0 : MvPolynomial σ (ZMod p)) := fun h _ => by
  rw [mul_zero]; exact killed_zero

lemma RKill.sum {e : ℕ} {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ (ZMod p)}
    (h : ∀ i ∈ s, RKill A e (g i)) : RKill A e (∑ i ∈ s, g i) :=
  Finset.sum_induction _ (RKill A e) (fun _ _ => RKill.add) (rkill_zero e) h

/-- With exclusive variables, a sum of variables is `2`-robustly Boolean. -/
lemma rkill_sum_sq {T : Finset σ} (hD : 2 ≤ D)
    (excl : ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → Killed A (X x * X x')) :
    RKill A 2 ((∑ x ∈ T, (X x : MvPolynomial σ (ZMod p))) ^ 2 - ∑ x ∈ T, X x) := by
  have hid : (∑ x ∈ T, (X x : MvPolynomial σ (ZMod p))) ^ 2 - ∑ x ∈ T, X x =
      ∑ x ∈ T, ∑ x' ∈ T, (if x = x' then X x * X x - X x else X x * X x') := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have : ∑ x' ∈ T, (if x = x' then X x * X x - X x else X x * X x') =
        ∑ x' ∈ T, X x * X x' - ∑ x' ∈ T, (if x = x' then (X x : MvPolynomial σ (ZMod p))
          else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      split_ifs with h
      · subst h; ring
      · ring
    rw [this, Finset.sum_ite_eq, if_pos hx]
  rw [hid]
  refine RKill.sum _ fun x hx => RKill.sum _ fun x' hx' => ?_
  split_ifs with h
  · refine RKill.of_cube ?_ (fun y hy => ?_)
    · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;>
        simp [totalDegree_X]
    · simp [hy x]
  · exact RKill.of_killed (excl x hx x' hx' h)
      ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))

end Subst

/-- **Corollary C2** (sums along routes).  Each variable `y` of `F′` goes to `∑_{x ∈ A_y} x`
(or `1 −` that, when `neg y`); the variables inside one `A_y` are exclusive (`x x′` killed).
If the substituted axioms of `F′` are killed, the same `V`, `U` evaluate `F′` through the
same degree `D` (`k = 1`, `e = 2`). -/
def WEval.pullbackSum {p : ℕ} [Fact p.Prime] {σ σ' : Type} [Finite σ'] {F : CNF σ} {D : ℕ}
    (E : WEval p F D) (hD : 2 ≤ D) {F' : CNF σ'} (Aset : σ' → Finset σ) (neg : σ' → Bool)
    (excl : ∀ y, ∀ x ∈ Aset y, ∀ x' ∈ Aset y, x ≠ x' → Killed E.A (X x * X x'))
    (hsat : ∀ C ∈ F', (C.card ≤ 3 ∧ Killed E.A (bind₁ (fun y => if neg y then
        1 - ∑ x ∈ Aset y, X x else ∑ x ∈ Aset y, X x) (violation p C))) ∨
      ∃ T : Finset σ', C = posClause T ∧ Killed E.A (bind₁ (fun y => if neg y then
        1 - ∑ x ∈ Aset y, X x else ∑ x ∈ Aset y, X x) ((∑ x ∈ T, X x) - 1))) :
    WEval p F' D :=
  E.pullback (k := 1) (e := 2) _
    (fun y => by
      split_ifs
      · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
        exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => by simp [totalDegree_X])
      · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => by simp [totalDegree_X]))
    hD
    (fun y => by
      have h := Subst.rkill_sum_sq hD (excl y)
      split_ifs
      · have : (1 - ∑ x ∈ Aset y, (X x : MvPolynomial σ (ZMod p))) ^ 2 -
            (1 - ∑ x ∈ Aset y, X x) = (∑ x ∈ Aset y, X x) ^ 2 - ∑ x ∈ Aset y, X x := by ring
        rw [this]; exact h
      · exact h)
    (by omega) (by omega) hsat

end TheoremP
