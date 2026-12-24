module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-! Filtered linear actions and elementary dimension estimates.
Independent implementation from the mathematical interface and standard linear algebra. -/

@[expose] public section
noncomputable section
namespace RankApprox
open MvPolynomial Module Submodule LinearMap Finset

abbrev RPoly (σ : Type) (p : ℕ) := MvPolynomial σ (ZMod p)

structure Action {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (σ : Type) (U : Submodule (ZMod p) V) (D : ℕ) where
  ev : RPoly σ p →ₗ[ZMod p] Module.End (ZMod p) V
  one : ev 1 = 1
  mul : ∀ a b : RPoly σ p, a.totalDegree + b.totalDegree ≤ D →
    ∀ v ∈ U, ev (a*b) v = ev a (ev b v)
  cube : ∀ a : RPoly σ p, a.totalDegree ≤ D →
    (∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → eval x a = 0) →
    ∀ v ∈ U, ev a v = 0

variable {p : ℕ} {V σ J : Type}
variable [AddCommGroup V] [Module (ZMod p) V]
variable {U W : Submodule (ZMod p) V} {D Δ : ℕ}

def gap (W B : Submodule (ZMod p) V) : ℕ :=
  finrank (ZMod p) W - finrank (ZMod p) ↥(W ⊓ B)

def Small (W B : Submodule (ZMod p) V) (t : ℕ) : Prop :=
  4^t * gap W B ≤ 2 * 3^t * finrank (ZMod p) W

theorem gap_bound (W B : Submodule (ZMod p) V) : gap W B ≤ finrank (ZMod p) W :=
  Nat.sub_le _ _

def bits (p : ℕ) (s : Finset J) (j : J) : ZMod p := by
  classical
  exact if j ∈ s then 1 else 0

def mix [Fintype J] (g : J → RPoly σ p) (c : J → ZMod p) : RPoly σ p :=
  ∑ j, C (c j) * g j

def approx [Fintype J] {t : ℕ} (g : J → RPoly σ p) (c : Fin t → J → ZMod p) : RPoly σ p :=
  ∏ i, (1-mix g (c i)^(p-1))

theorem mix_bits [Fintype J] (g : J → RPoly σ p) (s : Finset J) :
    mix g (bits p s) = ∑ i ∈ s, g i := by
  classical
  simp only [mix,bits,apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp


variable [Fact p.Prime]

def rk {T : Type} [AddCommGroup T] [Module (ZMod p) T]
    (W : Submodule (ZMod p) V) (F : V →ₗ[ZMod p] T) : ℕ :=
  finrank (ZMod p) ↥(W.map F)

def post (J : Type) (F : Module.End (ZMod p) V) : Module.End (ZMod p) (J → V) :=
  LinearMap.pi (fun j => F.comp (LinearMap.proj j))

@[simp] theorem post_apply (F : Module.End (ZMod p) V) (v : J → V) (j : J) :
    post J F v j = F (v j) := rfl

def stack (X : Action σ U D) (g : J → RPoly σ p) (P : RPoly σ p) :
    V →ₗ[ZMod p] (J → V) :=
  LinearMap.pi (fun j => X.ev (P * g j))

@[simp] theorem stack_apply (X : Action σ U D) (g : J → RPoly σ p) (P : RPoly σ p)
    (v : V) (j : J) : stack X g P v j = X.ev (P*g j) v := rfl

omit [Fact p.Prime] in
def errors (X : Action σ U D) (g : J → RPoly σ p) (P : RPoly σ p) : Submodule (ZMod p) V :=
  ⨅ j, ker (X.ev (P*g j))

theorem stack_ker (X : Action σ U D) (g : J → RPoly σ p) (P : RPoly σ p) :
    ker (stack X g P) = errors X g P := by
  ext v
  simp [errors, LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]

def expand (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Submodule (ZMod p) V :=
  ⨆ f : {f : RPoly σ p // f.totalDegree ≤ Δ}, W.map (X.ev f)

theorem expand_le {X : Action σ U D} {Z : Submodule (ZMod p) V}
    (h : ∀ f : RPoly σ p, f.totalDegree ≤ Δ → ∀ v ∈ W, X.ev f v ∈ Z) :
    expand X Δ W ≤ Z := by
  refine iSup_le fun f => ?_
  rintro _ ⟨v,hv,rfl⟩
  exact h f f.property v hv

theorem map_le_expand (X : Action σ U D) {f : RPoly σ p} (hf : f.totalDegree ≤ Δ) :
    W.map (X.ev f) ≤ expand X Δ W :=
  le_iSup (fun f : {f : RPoly σ p // f.totalDegree ≤ Δ} => W.map (X.ev f)) ⟨f,hf⟩

theorem le_expand (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) :
    W ≤ expand X Δ W := by
  have h := map_le_expand (W := W) X (f := 1) (show totalDegree (1 : RPoly σ p) ≤ Δ by simp)
  rw [X.one, Module.End.one_eq_id, Submodule.map_id] at h
  exact h

theorem expand_mono (X : Action σ U D) (Δ : ℕ) {W Z : Submodule (ZMod p) V}
    (h : W ≤ Z) : expand X Δ W ≤ expand X Δ Z :=
  expand_le fun f hf v hv => map_le_expand X hf ⟨v,h hv,rfl⟩

variable {X : Action σ U D} {v : V}

theorem Action.swap (X : Action σ U D) (A B : RPoly σ p)
    (h : A.totalDegree + B.totalDegree ≤ D) (hv : v ∈ U) :
    X.ev A (X.ev B v) = X.ev B (X.ev A v) := by
  rw [← X.mul A B h v hv, mul_comm]
  exact X.mul B A (by omega) v hv

theorem Action.three (X : Action σ U D) (A B C : RPoly σ p)
    (h : A.totalDegree + B.totalDegree + C.totalDegree ≤ D) (hv : v ∈ U) :
    X.ev A (X.ev B (X.ev C v)) = X.ev (A*B*C) v := by
  rw [← X.mul B C (by omega) v hv, ← X.mul A (B*C)
       ((Nat.add_le_add_left (totalDegree_mul B C) _).trans (by omega)) v hv, mul_assoc]

theorem Action.retract (X : Action σ U D) (A B : RPoly σ p)
    (h : (p-1)*A.totalDegree + A.totalDegree + B.totalDegree ≤ D) (hv : v ∈ U) :
    X.ev (A^(p-1)) (X.ev A (X.ev B v)) = X.ev A (X.ev B v) := by
  have hd := totalDegree_pow A (p-1)
  have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  rw [X.three _ _ _ (by omega) hv, ← pow_succ, Nat.sub_add_cancel hp,
    ← X.mul A B (by omega) v hv]
  have hg : (A^p*B-A*B).totalDegree ≤ D := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_pow _ _) _).trans (by
        have hh : p * A.totalDegree = (p-1)*A.totalDegree + A.totalDegree := by
          calc p * A.totalDegree = ((p-1)+1)*A.totalDegree := congrArg (fun x : ℕ => x * A.totalDegree) (Nat.sub_add_cancel hp).symm
            _ = _ := by rw [Nat.add_mul, one_mul]
        omega))
    · exact (totalDegree_mul _ _).trans (by omega)
  have hk := X.cube (A^p*B-A*B) hg (fun x _ => by simp [ZMod.pow_card]) v hv
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at hk

theorem Action.kill (X : Action σ U D) (A B C : RPoly σ p)
    (h : (p-1)*A.totalDegree+B.totalDegree+C.totalDegree ≤ D) (hv : v ∈ U)
    (hz : X.ev A (X.ev C v) = 0) :
    X.ev (A^(p-1)) (X.ev B (X.ev C v)) = 0 := by
  have hp : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  have ha := totalDegree_pow A (p-1)
  have hb := totalDegree_pow A (p-2)
  have he : p-2+1 = p-1 := by omega
  have hs : (p-2)*A.totalDegree+A.totalDegree = (p-1)*A.totalDegree := by
    calc (p-2)*A.totalDegree+A.totalDegree = ((p-2)+1)*A.totalDegree := by rw [Nat.add_mul,one_mul]
      _ = _ := congrArg (fun x : ℕ => x * A.totalDegree) he
  rw [X.three _ _ _ (by omega) hv]
  rw [show A^(p-1)*B*C = (A^(p-2)*B)*A*C by
    rw [← he, pow_succ]; ring]
  rw [← X.three _ _ _ (by
    have := totalDegree_mul (A^(p-2)) B; omega) hv, hz, map_zero]

theorem Action.mul_expand (hW : W ≤ U) (A B : RPoly σ p)
    (h : A.totalDegree+B.totalDegree+Δ ≤ D) :
    ∀ {y : V}, y ∈ expand X Δ W → X.ev (A*B) y = X.ev A (X.ev B y) := by
  have hl : expand X Δ W ≤ ker (X.ev (A*B) - (X.ev A).comp (X.ev B)) := by
    apply expand_le
    intro f hf v hv
    have hv' := hW hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero,
      ← X.mul (A*B) f ((Nat.add_le_add_right (totalDegree_mul _ _) _).trans (by omega)) v hv',
      X.three _ _ _ (by omega) hv']
  intro y hy
  have he := hl hy
  exact sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply] using he)

theorem approx_snoc [Fintype J] {t : ℕ} (g : J → RPoly σ p)
    (c : Fin t → J → ZMod p) (u : J → ZMod p) :
    approx g (Fin.snoc c u) = approx g c * (1-mix g u^(p-1)) := by
  simp [approx, Fin.prod_univ_castSucc]

omit [Fact p.Prime] in
theorem degree_sum {a : ℕ} (g : J → RPoly σ p) (s : Finset J)
    (hg : ∀ i, (g i).totalDegree ≤ a) : (∑ j ∈ s, g j).totalDegree ≤ a :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hg j)

theorem degree_step {a : ℕ} (P q : RPoly σ p) (hq : q.totalDegree ≤ a) :
    (P * (1-q^(p-1))).totalDegree ≤ P.totalDegree+(p-1)*a := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
  exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ hq)))

variable [FiniteDimensional (ZMod p) V]

theorem rk_as_gap {T : Type} [AddCommGroup T] [Module (ZMod p) T]
    (W : Submodule (ZMod p) V) (F : V →ₗ[ZMod p] T) : rk W F = gap W F.ker := by
  let f : W →ₗ[ZMod p] T := F.comp W.subtype
  have hr : f.range = W.map F := by
    ext t
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have hk : f.ker.map W.subtype = W ⊓ F.ker := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
    · rintro ⟨hw,hf⟩; exact ⟨⟨v,hw⟩,hf,rfl⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker f
  have hinj : Function.Injective (W.subtype : W →ₗ[ZMod p] V) := Subtype.val_injective
  have hkfin := (Submodule.finrank_map_subtype_eq W f.ker).symm
  rw [hk] at hkfin
  unfold rk gap
  rw [hr, hkfin] at hfin
  omega

theorem gap_mono {W Z B : Submodule (ZMod p) V} (h : W ≤ Z) : gap W B ≤ gap Z B := by
  rw [← Submodule.ker_mkQ B, ← rk_as_gap, ← rk_as_gap]
  exact Submodule.finrank_mono (Submodule.map_mono h)

theorem gap_step {W B C : Submodule (ZMod p) V} :
    gap W (B ⊓ C) = gap W B + gap (W ⊓ B) C := by
  unfold gap
  rw [← inf_assoc]
  have h1 := Submodule.finrank_mono (show W ⊓ B ≤ W from inf_le_left)
  have h2 := Submodule.finrank_mono (show W ⊓ B ⊓ C ≤ W ⊓ B from inf_le_left)
  omega

theorem gap_inf_le (W B C : Submodule (ZMod p) V) :
    gap W (B ⊓ C) ≤ gap W B + gap W C := by
  rw [gap_step]
  exact Nat.add_le_add_left (gap_mono (B:=C) (show W ⊓ B ≤ W from inf_le_left)) _

theorem gap_sum_le {ι : Type} (W : Submodule (ZMod p) V) (s : Finset ι)
    (fam : ι → Submodule (ZMod p) V) :
    gap W (⨅ i ∈ s, fam i) ≤ ∑ i ∈ s, gap W (fam i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⨅ i ∈ (∅ : Finset ι), fam i) = ⊤ := top_unique (le_iInf fun i => le_iInf fun h => (notMem_empty i h).elim)
    rw [he,gap,inf_top_eq,Nat.sub_self]
    simp
  | insert i s hi ih =>
    rw [Finset.iInf_insert, Finset.sum_insert hi]
    exact (gap_inf_le _ _ _).trans (Nat.add_le_add_left ih _)

theorem positive_dim {W : Submodule (ZMod p) V} (h : W ≠ ⊥) :
    0 < finrank (ZMod p) W := Submodule.one_le_finrank_iff.mpr h

theorem common {ι : Type} (W : Submodule (ZMod p) V) (hn : W ≠ ⊥)
    (s : Finset ι) (fam : ι → Submodule (ZMod p) V) {t : ℕ}
    (hs : ∀ i ∈ s, Small W (fam i) t) (ht : 2*3^t*s.card < 4^t) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ s, v ∈ fam i := by
  classical
  let K := W ⊓ ⨅ i ∈ s, fam i
  have h1 := Nat.mul_le_mul_left (4^t) (gap_sum_le W s fam)
  have h2 : 4^t * (∑ i ∈ s, gap W (fam i)) ≤
      s.card * (2*3^t*finrank (ZMod p) W) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ s, (2*3^t*finrank (ZMod p) W) := Finset.sum_le_sum hs
      _ = _ := by simp
  have hp := positive_dim hn
  have hs' := Nat.mul_lt_mul_of_pos_right ht hp
  have hg : gap W (⨅ i ∈ s, fam i) < finrank (ZMod p) W := by
    by_contra! hh
    have h3 := Nat.mul_le_mul_left (4^t) hh
    have h4 := h3.trans (h1.trans h2)
    rw [show s.card*(2*3^t*finrank (ZMod p) W)=2*3^t*s.card*finrank (ZMod p) W by ring] at h4
    omega
  have hK : K ≠ ⊥ := by
    intro he; unfold gap at hg
    change finrank (ZMod p) W - finrank (ZMod p) K < _ at hg
    rw [he] at hg
    simp at hg
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff K).mp hK
  refine ⟨v,hv.1,hne,?_⟩
  intro i hi
  have hle : K ≤ fam i := (show K ≤ ⨅ i ∈ s, fam i from inf_le_right).trans
    ((iInf_le (fun i => ⨅ _ : i ∈ s, fam i) i).trans (iInf_le (fun _ : i ∈ s => fam i) hi))
  exact hle hv

end RankApprox
