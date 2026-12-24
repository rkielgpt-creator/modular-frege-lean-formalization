module

public import TheoremP.GradedSelect

@[expose] public section

/-! Binary selection in a filtered representation, with errors measured
after multiplication by one polynomial from the family. -/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V J : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {D η H κ h a : ℕ}

def System.test (E : System p σ V) (g : J → Poly p σ) (P : Poly p σ) (s : ℕ) :
    V →ₗ[ZMod p] (J → (V ⧸ E.R s)) :=
  LinearMap.pi fun j => (E.R s).mkQ.comp (E.ev (P * g j))

lemma test_apply (g : J → Poly p σ) (P : Poly p σ) (s : ℕ) (v : V) (j : J) :
    E.test g P s v j = (E.R s).mkQ (E.ev (P * g j) v) := rfl

lemma ker_test (g : J → Poly p σ) (P : Poly p σ) (s : ℕ) :
    ker (E.test g P s) = E.Bad g P s := by
  ext v
  simp only [mem_ker,System.Bad,mem_iInf,mem_comap,funext_iff,test_apply,Pi.zero_apply,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

lemma System.eqPow (E : System p σ V) (f : Poly p σ) : E.ev (f^p) = E.ev f := by
  have e := E.cube (f^p-f) (by intro x _; rw [map_sub,map_pow,ZMod.pow_card, sub_self])
  rwa [map_sub,sub_eq_zero] at e

lemma System.comm (E : System p σ V) (f g : Poly p σ) (v : V) :
    E.ev f (E.ev g v) = E.ev g (E.ev f v) := by
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply]

lemma System.recover (E : System p σ V) {f : Poly p σ} (v : V)
    (hd : f.totalDegree ≤ a) (room : h+(p-2)*a ≤ D)
    (hz : E.ev f (E.ev f v) ∈ E.R h) : E.ev f v ∈ E.R D := by
  have hpow : totalDegree (f^(p-2)) ≤ (p-2)*a :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hd)
  have hh := E.monoR room (E.raiseR hpow hz)
  have hp := (Fact.out (p:=p.Prime)).two_le
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,← pow_succ,← pow_succ,
    show p-2+1+1=p by omega,E.eqPow] at hh
  exact hh

lemma System.overlap (E : System p σ V) {f q : Poly p σ} (v w : V)
    (hf : f.totalDegree ≤ a) (hq : q.totalDegree ≤ a) (room : h+a+(p-2)*a ≤ D)
    (he : E.ev f v - E.ev q w ∈ E.R h) (hk : E.ev f w ∈ E.R h) :
    E.ev f v ∈ E.R D := by
  have hd := E.raiseR hf he
  rw [map_sub,E.comm f q w] at hd
  exact E.recover v hf room ((Submodule.sub_mem_iff_left _ (E.raiseR hq hk)).mp hd)

lemma test_sum (E : System p σ V) (g : J → Poly p σ) (P : Poly p σ) (s : ℕ) (t : Finset J) :
    (∑ j ∈ t, (E.test g P s).comp (E.ev (g j))) =
    (E.test g P s).comp (E.ev (∑ j ∈ t, g j)) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,map_sum]

variable [FiniteDimensional (ZMod p) V] [Fintype J]
  {W Z : Submodule (ZMod p) V} {g : J → Poly p σ} {P : Poly p σ}

lemma graded_overlap (hc : Control E D η H κ) (hw : W ≤ E.A 0) (ha : a ≤ η)
    (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h)
    (room : h+η+a+(p-2)*a ≤ D)
    (i : J) (t : Finset J) :
    let F := E.test g P (h+η)
    let G := fun j => F.comp (E.ev (g j))
    finrank (ZMod p) ↥(W.map (G i) ⊓ (W ⊓ ker (G i)).map (∑ j ∈ t, G j)) ≤
      Fintype.card J * κ := by
  intro F G
  have hsum : (∑ j ∈ t, G j) = F.comp (E.ev (∑ j ∈ t, g j)) := test_sum _ _ _ _ _
  rw [hsum]
  refine stack_loss hc (by omega) _ ?_
  rintro y ⟨⟨v,hv,he⟩,⟨w,⟨_,hk⟩,he'⟩⟩ j
  let f := P * g j
  have hf : f.totalDegree ≤ h :=
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left (hg j) _).trans hP)
  let q := ∑ j ∈ t, g j
  have hd : E.ev f (E.ev (g i) v) ∈ E.A (h+η) := by
    have hh := E.raiseA hf (E.raiseA ((hg i).trans ha) (hw hv))
    rwa [zero_add,add_comm η h] at hh
  have heq := congrFun (he.trans he'.symm) j
  change (E.R (h+η)).mkQ (E.ev f (E.ev (g i) v)) =
    (E.R (h+η)).mkQ (E.ev f (E.ev q w)) at heq
  rw [mkQ_apply,mkQ_apply,Submodule.Quotient.eq,E.comm f (g i), E.comm f q] at heq
  have hk' := congrFun (show G i w = 0 from hk) j
  change (E.R (h+η)).mkQ (E.ev f (E.ev (g i) w)) = 0 at hk'
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero,E.comm f (g i)] at hk'
  refine ⟨_,⟨hd,?_⟩,congrFun he j⟩
  rw [E.comm f (g i)]
  exact E.overlap _ _ (hg i) (degree_sum g t hg) room heq hk'

lemma graded_gap (W B C : Submodule (ZMod p) V) :
    gap W C ≤ gap W B + gap (W ⊓ B) C := by
  rw [← gap_step]
  have h := Submodule.finrank_mono (show W ⊓ (B ⊓ C) ≤ W ⊓ C from
    inf_le_inf_left _ inf_le_right)
  unfold gap
  omega

lemma graded_stack (hc : Control E D η H κ) (hw : W ≤ E.A 0)
    (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h) (hd : h ≤ D)
    (kill : ∀ v ∈ W, ∀ j, E.ev (P*g j) v ∈ E.R D) :
    gap W (E.Bad g P h) ≤ Fintype.card J * κ := by
  rw [← ker_test,← rk_as_gap]
  refine stack_loss hc hd _ ?_
  rintro _ ⟨v,hv,rfl⟩ j
  have he : totalDegree (P*g j) ≤ h :=
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left (hg j) _).trans hP)
  have hd' := E.raiseA he (hw hv)
  rw [zero_add] at hd'
  exact ⟨_,⟨hd',kill _ hv j⟩,rfl⟩

lemma graded_pick (hc : Control E D η H κ) (hw : W ≤ E.A 0) (ha : a ≤ η)
    (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h)
    (room : h+η+a+(p-2)*a ≤ D) :
    ∃ c : J → ZMod p, totalDegree (mix g c) ≤ a ∧
      gap W (E.Bad g P h) ≤ 2 * gap (W.map (E.ev (mix g c))) (E.Bad g P (h+η)) +
        Fintype.card J * (Fintype.card J * κ) + Fintype.card J * κ := by
  let F := E.test g P (h+η)
  let G := fun j => F.comp (E.ev (g j))
  let B := ⨅ i ∈ (univ : Finset J), ker (G i)
  obtain ⟨t,_,ht⟩ := graded_select univ W G (Fintype.card J * κ)
    (fun Y hY i t => graded_overlap hc (hY.trans hw) ha hg hP room i t)
  have hsum : (∑ j ∈ t, G j) = (E.test g P (h+η)).comp (E.ev (∑ j ∈ t, g j)) :=
    test_sum _ _ _ _ _
  rw [card_univ,hsum,rk,Submodule.map_comp] at ht
  have hl : gap (W ⊓ B) (E.Bad g P h) ≤ Fintype.card J * κ := by
    refine graded_stack hc (inf_le_left.trans hw) hg hP (by omega) ?_
    rintro v ⟨_,hv⟩ j
    have hz : G j v = 0 :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv j) (mem_univ j)
    have h0 := congrFun hz j
    change (E.R (h+η)).mkQ (E.ev (P*g j) (E.ev (g j) v)) = 0 at h0
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero,E.comm (P*g j) (g j),
        mul_comm P,map_mul,Module.End.mul_apply] at h0
    rw [mul_comm P,map_mul,Module.End.mul_apply]
    exact E.recover _ (hg j) (by omega) h0
  refine ⟨bits p t,deg_mix _ hg,?_⟩
  rw [mix_bits,← ker_test (E := E) g P (h+η),← rk_as_gap]
  exact (graded_gap W B _).trans (Nat.add_le_add ht hl)

end TheoremP.Graded
