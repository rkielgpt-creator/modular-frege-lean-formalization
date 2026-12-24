module

public import RankApprox.Growth

/-! Independent implementation of rank reduction and the common evaluation window,
based on Xiao arXiv:2612.22450v1, Lemmas 3.3–3.4. -/

@[expose] public section
noncomputable section
namespace RankApprox
open MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V J : Type}
  [AddCommGroup V] [Module (ZMod p) V]
  {U W : Submodule (ZMod p) V} {D Δ a : ℕ} {X : Action σ U D}
  {g : J → RPoly σ p} {P : RPoly σ p}

omit [Fact p.Prime] in
structure Room (g : J → RPoly σ p) (P : RPoly σ p) (a D : ℕ) : Prop where
  low : ∀ j, (g j).totalDegree ≤ a
  space : P.totalDegree + (p+1)*a ≤ D

theorem room_bound (h : Room g P a D) (i j k : J) :
    (p-1)*(g i).totalDegree + (g j).totalDegree + (P*g k).totalDegree ≤ D := by
  have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  have ha := Nat.mul_le_mul_left (p-1) (h.low i)
  have hb := h.low j
  have hc := (totalDegree_mul P (g k)).trans (Nat.add_le_add_left (h.low k) _)
  have he : (p-1)*a+a+a = (p+1)*a := by
    calc (p-1)*a+a+a = (p-1+1+1)*a := by ring
      _ = _ := congrArg (fun x : ℕ => x*a) (by omega)
  have hd := h.space
  omega

theorem Room.fixes (h : Room g P a D) (hw : W ≤ U) (i : J)
    (y : J → V) (hy : y ∈ (W.map (stack X g P))) :
    post J (X.ev (g i^(p-1))) (post J (X.ev (g i)) y) = post J (X.ev (g i)) y := by
  obtain ⟨v,hv,rfl⟩ := hy
  funext j
  simp only [post_apply,stack_apply]
  exact X.retract _ _ (room_bound h i i j) (hw hv)

theorem Room.kills (h : Room g P a D) (hw : W ≤ U) (i j : J)
    (y : J → V) (hy : y ∈ (W.map (stack X g P)))
    (hz : post J (X.ev (g i)) y = 0) :
    post J (X.ev (g i^(p-1))) (post J (X.ev (g j)) y) = 0 := by
  obtain ⟨v,hv,rfl⟩ := hy
  funext k
  simp only [post_apply,stack_apply,Pi.zero_apply]
  have h0 := congrFun hz k
  exact X.kill _ _ _ (room_bound h i j k) (hw hv) (by simpa using h0)

theorem Room.separates (h : Room g P a D) (hw : W ≤ U) (y : J → V)
    (hy : y ∈ (W.map (stack X g P))) (hz : ∀ i, post J (X.ev (g i)) y = 0) : y=0 := by
  obtain ⟨v,hv,rfl⟩ := hy
  funext i
  simp only [stack_apply,Pi.zero_apply]
  have hd : (g i).totalDegree+P.totalDegree ≤ D := by
    have hb := room_bound h i i i
    have hl := h.space
    have hp : 1 ≤ p+1 := by omega
    have hle : a ≤ (p+1)*a := by simpa using Nat.mul_le_mul_right a hp
    have hgi := h.low i
    omega
  have he := congrFun (hz i) i
  simp only [post_apply,stack_apply,Pi.zero_apply] at he
  have hroom := room_bound h i i i
  have hk := X.kill (g i) 1 (P*g i) (by simp only [totalDegree_one]; omega)
    (hw hv) he
  have hk' : X.ev (g i^(p-1)) (X.ev (P*g i) v) = 0 := by
    simpa [X.one] using hk
  rw [mul_comm, X.mul _ _ hd v (hw hv)] at hk' ⊢
  have hi := h.low i
  have ha := Nat.mul_le_mul_left (p-1) hi
  have hsp := h.space
  have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  have hq : (p-1)*a+a ≤ (p+1)*a := by
    calc
      (p-1)*a+a = ((p-1)+1)*a := by ring
      _ = p*a := congrArg (fun z : ℕ => z*a) (by omega)
      _ ≤ (p+1)*a := Nat.mul_le_mul_right _ (by omega)
  have hr := X.retract (g i) P (by omega) (hw hv)
  exact hr.symm.trans hk'

theorem Room.through (h : Room g P a D) (hw : W ≤ U) (s : Finset J) :
    (W.map (stack X g P)).map (∑ i ∈ s,post J (X.ev (g i))) =
      (W.map (X.ev (∑ i ∈ s,g i))).map (stack X g P) := by
  rw [← Submodule.map_comp,← Submodule.map_comp]
  apply le_antisymm <;> rintro _ ⟨v,hv,rfl⟩ <;> refine ⟨v,hv,?_⟩
  all_goals
    have hs := degree_sum g s h.low
    have he : (∑ i ∈ s, post J (X.ev (g i))) (stack X g P v) =
        stack X g P (X.ev (∑ i ∈ s,g i) v) := by
      funext j
      simp only [LinearMap.sum_apply,Finset.sum_apply,post_apply,stack_apply]
      rw [map_sum,LinearMap.sum_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hd := room_bound h i i j
      have hl := totalDegree_mul P (g j)
      have hp : 1 ≤ p+1 := by omega
      have hpa : 2 ≤ p+1 := by have := (Fact.out (p := p.Prime)).two_le; omega
      have ha : 2*a ≤ (p+1)*a := Nat.mul_le_mul_right _ hpa
      have hp' := h.space
      have hj := h.low j
      have hii := h.low i
      exact X.swap _ _ (by omega) (hw hv)
    simp only [LinearMap.comp_apply]
    first | exact he | exact he.symm

variable [FiniteDimensional (ZMod p) V]

theorem Room.pick [Fintype J] (h : Room g P a D) (hw : W ≤ U) :
    ∃ c, (mix g c).totalDegree ≤ a ∧ gap W (errors X g P) ≤
      2 * gap (W.map (X.ev (mix g c))) (errors X g P) := by
  let Y := W.map (stack X g P)
  let G := fun i => post J (X.ev (g i))
  let T := fun i => post J (X.ev (g i^(p-1)))
  obtain ⟨s,hs⟩ := retain Y G T (h.fixes hw) (h.kills hw) (h.separates hw)
  refine ⟨bits p s,?_⟩
  rw [mix_bits]
  refine ⟨degree_sum g s h.low,?_⟩
  rw [← stack_ker, ← rk_as_gap, ← rk_as_gap]
  change finrank (ZMod p) Y ≤ 2*finrank (ZMod p) ((W.map (X.ev (∑ i ∈ s,g i))).map (stack X g P))
  rw [← h.through hw]
  exact hs

theorem preserves_kernel {q : RPoly σ p} (hw : W ≤ U) (hg : ∀ i,(g i).totalDegree ≤ a)
    (hq : q.totalDegree ≤ a) (room : P.totalDegree+(p+1)*a+Δ ≤ D) :
    expand X Δ W ⊓ errors X g P ≤ errors X g (P*(1-q^(p-1))) := by
  rintro y ⟨hy,hz⟩
  simp only [errors,Submodule.mem_iInf,LinearMap.mem_ker] at hz ⊢
  intro i
  have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  have h0 : (1-q^(p-1)).totalDegree ≤ (p-1)*a :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)))
  have h1 := (totalDegree_mul P (g i)).trans (Nat.add_le_add_left (hg i) _)
  have hh : (p-1)*a+a ≤ (p+1)*a := by
    calc
      (p-1)*a+a = ((p-1)+1)*a := by ring
      _ = p*a := congrArg (fun z : ℕ => z*a) (by omega)
      _ ≤ (p+1)*a := Nat.mul_le_mul_right _ (by omega)
  rw [show P*(1-q^(p-1))*g i=(1-q^(p-1))*(P*g i) by ring,
    Action.mul_expand hw _ _ (by omega) hy]
  have hz' : X.ev (P*g i) y = 0 := (iInf_le (fun j => ker (X.ev (P*g j))) i) hz
  rw [hz',map_zero]

theorem gains_image {q : RPoly σ p} (hw : W ≤ U) (hg : ∀ i,(g i).totalDegree ≤ a)
    (hq : q.totalDegree ≤ a) (room : P.totalDegree+(p+1)*a ≤ D) :
    W.map (X.ev q) ≤ errors X g (P*(1-q^(p-1))) := by
  rintro _ ⟨v,hv,rfl⟩
  simp only [errors,Submodule.mem_iInf,LinearMap.mem_ker]
  intro i
  have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  have h0 : (1-q^(p-1)).totalDegree ≤ (p-1)*a :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)))
  have h1 := totalDegree_mul P (1-q^(p-1))
  have h2 := totalDegree_mul (P*(1-q^(p-1))) (g i)
  have hi := hg i
  have h3 : (p-1)*a+a+a = (p+1)*a := by
    calc (p-1)*a+a+a = (p-1+1+1)*a := by ring
      _ = _ := congrArg (fun z : ℕ => z*a) (by omega)
  rw [← X.mul _ _ (by omega) v (hw hv)]
  apply X.cube _ ((totalDegree_mul _ _).trans (by omega)) _ v (hw hv)
  intro x _
  rw [show P*(1-q^(p-1))*g i*q = P*g i*(q-q^p) by
    calc P*(1-q^(p-1))*g i*q = P*g i*(q-q^((p-1)+1)) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel hp]]
  simp [ZMod.pow_card]

theorem compress [Fintype J] (hm : Minimum X Δ W) (ha : a ≤ Δ)
    (hg : ∀ i,(g i).totalDegree ≤ a) (room : P.totalDegree+(p+1)*a+Δ ≤ D) :
    ∃ c, (mix g c).totalDegree ≤ a ∧
      4*gap (expand X Δ W) (errors X g (P*(1-mix g c^(p-1)))) ≤
      3*gap (expand X Δ W) (errors X g P) := by
  let Z := expand X Δ W
  let B := errors X g P
  have hRoom : Room g P a D := ⟨hg,by omega⟩
  obtain ⟨c,hc,hpick⟩ := hRoom.pick hm.sub
  refine ⟨c,hc,?_⟩
  let q := mix g c
  let B' := errors X g (P*(1-q^(p-1)))
  let Y := W.map (X.ev q)
  have hyz : Y ≤ Z := map_le_expand X (hc.trans ha)
  have hYB : Y ≤ B' := gains_image hm.sub hg hc (by omega)
  have hK : Z ⊓ B ≤ B' := preserves_kernel hm.sub hg hc room
  have hcomp : gap Z B ≤ 2*gap W B := hm.compare B
    (stable hm.sub hg (by
      have h := Nat.mul_le_mul_right a (show 1 ≤ p+1 by omega)
      simp at h; omega))
  have hgain := kernel_gain (stack X g P) Y Z B' hyz (by rwa [stack_ker]) hYB
  rw [rk_as_gap,rk_as_gap,stack_ker] at hgain
  change gap Z B' + gap Y B ≤ gap Z B at hgain
  change gap W B ≤ 2*gap Y B at hpick
  change 4*gap Z B' ≤ 3*gap Z B
  omega

theorem iterate [Fintype J] {t : ℕ} (hm : Minimum X Δ W) (ha : a ≤ Δ)
    (hg : ∀ i,(g i).totalDegree ≤ a) (room : (t*(p-1)+3)*a+Δ ≤ D) :
    ∃ c : Fin t → J → ZMod p, (approx g c).totalDegree ≤ t*(p-1)*a ∧
      4^t * gap (expand X Δ W) (errors X g (approx g c)) ≤
        3^t * finrank (ZMod p) (expand X Δ W) := by
  induction t with
  | zero => exact ⟨Fin.elim0,by simp [approx], by simpa [approx] using gap_bound (expand X Δ W) (errors X g 1)⟩
  | succ t ih =>
    have hr : (t*(p-1)+3)*a+Δ ≤ D := by
      have hle := Nat.mul_le_mul_right (p-1) (Nat.le_succ t)
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right a (Nat.add_le_add_right hle 3)) Δ).trans room
    obtain ⟨c,hc,hi⟩ := ih hr
    have hb : (approx g c).totalDegree+(p+1)*a+Δ ≤ D := by
      have hp : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
      have he : (t.succ*(p-1)+3)*a = t*(p-1)*a+(p+2)*a := by
        have h1 : t.succ*(p-1) = t*(p-1)+(p-1) := Nat.succ_mul _ _
        have h2 : t.succ*(p-1)+3 = t*(p-1)+(p+2) := by rw [h1]; omega
        exact (congrArg (fun z : ℕ => z*a) h2).trans (Nat.add_mul _ _ _)
      rw [he] at room
      have he' := Nat.mul_le_mul_right a (show p+1 ≤ p+2 by omega)
      omega
    obtain ⟨u,hu,hcmp⟩ := compress hm ha hg hb
    refine ⟨Fin.snoc c u,?_⟩
    rw [approx_snoc]
    constructor
    · have he := degree_step (approx g c) (mix g u) hu
      rw [Nat.succ_mul, Nat.add_mul]
      omega
    · rw [pow_succ,pow_succ]
      have h1 := Nat.mul_le_mul_left (4^t) hcmp
      have h2 := Nat.mul_le_mul_right 3 hi
      calc
        _ ≤ 4^t * (3*gap (expand X Δ W) (errors X g (approx g c))) := by
          simpa [mul_assoc] using h1
        _ ≤ _ := by simpa [mul_assoc,mul_left_comm,mul_comm] using h2

omit [Fact p.Prime] [FiniteDimensional (ZMod p) V] in
structure Window (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Prop where
  sub : W ≤ U
  ne : W ≠ ⊥
  shrink : ∀ {J : Type} [Fintype J] (g : J → RPoly σ p) (a t : ℕ),
    a ≤ Δ → (∀ i,(g i).totalDegree ≤ a) → (t*(p-1)+3)*a+Δ ≤ D →
    ∃ c : Fin t → J → ZMod p, Small W (errors X g (approx g c)) t

theorem Minimum.window (hm : Minimum X Δ W) : Window X Δ W := by
  refine ⟨hm.sub,hm.ne,?_⟩
  intro J _ g a t ha hg room
  obtain ⟨c,_,hc⟩ := iterate hm ha hg room
  refine ⟨c,?_⟩
  unfold Small
  have h1 := Nat.mul_le_mul_left (4^t) (gap_mono (B:=errors X g (approx g c)) (le_expand X Δ W))
  have h2 := Nat.mul_le_mul_left (3^t) hm.upper
  calc
    _ ≤ _ := h1
    _ ≤ _ := hc
    _ ≤ _ := h2
    _ = _ := by ring

theorem window_exists (X : Action σ U D) (Δ : ℕ) (hn : U ≠ ⊥)
    (hd : finrank (ZMod p) V ≤ 2*finrank (ZMod p) U) : ∃ W, Window X Δ W := by
  obtain ⟨W,hW⟩ := minimum_exists X Δ hn hd
  exact ⟨W,hW.window⟩
end RankApprox
