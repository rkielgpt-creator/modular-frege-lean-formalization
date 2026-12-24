module

public import TheoremP.GradedPick

@[expose] public section

/-! For a fixed expansion level η and a running approximation level h,
compare the error on W at h to the error on Z at h+η. Each step increases
h by (p-1)a. -/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V J : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {D η H κ h a : ℕ}
  {g : J → Poly p σ} {P q : Poly p σ}

lemma system_bad_base (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h) :
    E.R η ≤ E.Bad g P (h+η) := by
  refine le_iInf fun j => ?_
  intro v hv
  have hd : totalDegree (P*g j) ≤ h :=
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left (hg j) _).trans hP)
  rw [mem_comap,add_comm h η]
  exact E.raiseR hd hv

lemma system_bad_preserve (hq : q.totalDegree ≤ a) :
    E.Bad g P (h+η) ≤ E.Bad g (P*(1-q^(p-1))) (h+(p-1)*a+η) := by
  intro v hv
  rw [System.Bad,mem_iInf] at hv ⊢
  intro j
  have hz : E.ev (P*g j) v ∈ E.R (h+η) := hv j
  have hd : totalDegree (1-q^(p-1)) ≤ (p-1)*a := deg_factor hq
  rw [mem_comap,mul_comm P,mul_assoc,map_mul,Module.End.mul_apply,
    show h+(p-1)*a+η=h+η+(p-1)*a by omega]
  exact E.raiseR hd hz

lemma system_bad_gain {W : Submodule (ZMod p) V} (s : ℕ) :
    W.map (E.ev q) ≤ E.Bad g (P*(1-q^(p-1))) s := by
  refine le_iInf fun j => ?_
  rintro _ ⟨v,_,rfl⟩
  have hp := (Fact.out (p:=p.Prime)).two_le
  have hz : E.ev ((P*(1-q^(p-1))*g j)*q) = 0 := by
    apply E.cube
    intro x _
    rw [mul_right_comm,mul_assoc P,sub_mul,one_mul,← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ p by omega),map_mul,map_mul,map_sub,map_pow,
      ZMod.pow_card,sub_self,mul_zero,zero_mul]
  rw [mem_comap,← Module.End.mul_apply,← map_mul,hz,LinearMap.zero_apply]
  exact Submodule.zero_mem _

variable [FiniteDimensional (ZMod p) V] {W Z : Submodule (ZMod p) V}

omit [FiniteDimensional (ZMod p) V] in
lemma system_bad_compare (win : GoodWindow E D η H W Z)
    (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h) :
    gap Z (E.Bad g P (h+η)) ≤ 2 * gap W (E.Bad g P h) := by
  refine win.compare _ _ (system_bad_base hg hP) ?_
  intro f hf
  refine le_iInf fun j => ?_
  rintro _ ⟨v,⟨_,hv⟩,rfl⟩
  have hz : E.ev (P*g j) v ∈ E.R h := (Submodule.mem_iInf _).mp hv j
  rw [mem_comap,E.comm]
  exact E.raiseR hf hz

variable [Fintype J]

theorem graded_compress (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (ha : a ≤ η) (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h)
    (room : h+η+(p-1)*a ≤ D) :
    ∃ c : J → ZMod p, totalDegree (mix g c) ≤ a ∧
      4*gap Z (E.Bad g (P*(1-(mix g c)^(p-1))) (h+(p-1)*a+η)) ≤
        3*gap Z (E.Bad g P (h+η)) +
          2*(Fintype.card J * (Fintype.card J * κ) + Fintype.card J * κ) := by
  have hp := (Fact.out (p:=p.Prime)).two_le
  have hpa : (p-1)*a=(p-2)*a+a := by
    rw [show p-1=p-2+1 by omega,Nat.succ_mul]
  obtain ⟨c,hq,hpick⟩ := graded_pick hc win.sub ha hg hP (by omega)
  have hcmp := system_bad_compare win hg hP
  have hgain := kernel_gain (E.test g P (h+η)) (W.map (E.ev (mix g c))) Z
    (E.Bad g (P*(1-(mix g c)^(p-1))) (h+(p-1)*a+η))
    (win.mapping (hq.trans ha))
    (by rw [ker_test]; exact inf_le_right.trans (system_bad_preserve hq))
    (system_bad_gain _)
  rw [rk_as_gap,rk_as_gap,ker_test] at hgain
  exact ⟨c,hq,by omega⟩

end TheoremP.Graded
