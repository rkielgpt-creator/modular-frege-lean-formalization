module

public import TheoremP.GradedCompress
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Iterated selection on a graded system. The cap is used at the maximum
child degree η and the error is charged only to actual children.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V J : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {E : System p σ V} {D η H κ : ℕ}
  {W Z : Submodule (ZMod p) V}

lemma gap_target {B C : Submodule (ZMod p) V} (h : B ≤ C) :
    gap W C ≤ gap W B := by
  have hm := Submodule.finrank_mono (show W ⊓ B ≤ W ⊓ C from inf_le_inf_left _ h)
  unfold gap
  omega

private lemma rank_succ {t X Y w c : ℕ}
    (ih : 4^t * X ≤ 2*3^t*w + 4^t*c) (step : 4*Y ≤ 3*X + c) :
    4^(t+1)*Y ≤ 2*3^(t+1)*w + 4^(t+1)*c := by
  rw [pow_succ,pow_succ]
  linarith only [Nat.mul_le_mul_left (4^t) step, Nat.mul_le_mul_left 3 ih]

variable [Fintype J]

lemma graded_iterate (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    {g : J → Poly p σ} {a t : ℕ} (ha : a ≤ η) (hg : ∀ j, (g j).totalDegree ≤ a)
    (room : t*(p-1)*a+a+η ≤ D) :
    ∃ c : Fin t → J → ZMod p, totalDegree (approx g c) ≤ t*(p-1)*a ∧
      4^t * gap Z (E.Bad g (approx g c) (t*(p-1)*a+a+η)) ≤
        2*3^t*finrank (ZMod p) W +
        4^t * (2*(Fintype.card J * (Fintype.card J * κ) + Fintype.card J * κ)) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · simp [approx]
    · simp only [pow_zero,one_mul,mul_one]
      have hd : (approx g (t:=0) (fun _ _ => 0)).totalDegree + a ≤ 0*(p-1)*a + a :=
        by simp [approx]
      exact (gap_target (system_bad_base hg hd)).trans
        (win.upper.trans (Nat.le_add_right _ _))
  | succ t ih =>
    rw [Nat.succ_mul t (p-1),Nat.add_mul] at room
    obtain ⟨c,hcdeg,hcstep⟩ := ih (by omega)
    obtain ⟨u,hudeg,hstep⟩ := graded_compress hc win ha hg
      (Nat.add_le_add_right hcdeg a) (by omega)
    refine ⟨Fin.snoc c u,?_,?_⟩
    · rw [approx_snoc,Nat.succ_mul t (p-1),Nat.add_mul]
      exact (degree_step _ _ hudeg).trans (Nat.add_le_add_right hcdeg _)
    · rw [approx_snoc,Nat.succ_mul t (p-1),Nat.add_mul,
        show t*(p-1)*a+(p-1)*a+a+η=t*(p-1)*a+a+(p-1)*a+η by omega]
      exact rank_succ hcstep hstep

lemma graded_finish (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    {g : J → Poly p σ} {a h s : ℕ} {P : Poly p σ}
    (hg : ∀ j, (g j).totalDegree ≤ a) (hP : P.totalDegree+a ≤ h)
    (hhs : h ≤ s) (hd : h+η ≤ D) :
    gap W (E.Bad g P s) ≤ gap Z (E.Bad g P (h+η)) + Fintype.card J * κ := by
  have hle : E.Bad g P h ≤ E.Bad g P s := by
    intro v hv
    exact (Submodule.mem_iInf _).mpr fun j =>
      E.monoR hhs ((Submodule.mem_iInf _).mp hv j)
  refine (gap_target hle).trans ((graded_gap _ (E.Bad g P (h+η)) _).trans
    (Nat.add_le_add (gap_mono win.incl) ?_))
  refine graded_stack hc (inf_le_left.trans win.sub) hg hP (by omega) ?_
  rintro v ⟨_,hv⟩ j
  exact E.monoR hd ((Submodule.mem_iInf _).mp hv j)

private lemma rank_final {t X Y w m k : ℕ}
    (step : Y ≤ X + m*k)
    (ih : 4^t * X ≤ 2*3^t*w + 4^t*(2*(m*(m*k)+m*k))) :
    4^t*Y ≤ 2*3^t*w + 4^t*(100*(m+1)^3*k) := by
  have cost : 2*(m*(m*k)+m*k)+m*k ≤ 100*(m+1)^3*k := by
    rw [show 2*(m*(m*k)+m*k)+m*k=(2*m^2+3*m)*k by ring]
    exact Nat.mul_le_mul_right _ (by
      linarith only [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3)])
  linarith only [ih,Nat.mul_le_mul_left (4^t) step,Nat.mul_le_mul_left (4^t) cost]

theorem shrink (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (g : J → Poly p σ) (a t Δ : ℕ) (ha : a ≤ η) (hg : ∀ j, (g j).totalDegree ≤ a)
    (_ht : 1 ≤ t) (hΔ : rate p t * a ≤ Δ) (hη : η ≤ Δ) (hD : 16*Δ ≤ D) :
    ∃ c : Fin t → J → ZMod p, 4^t * gap W (E.Bad g (approx g c) (2*Δ)) ≤
      2*3^t*finrank (ZMod p) W + 4^t*(100*(Fintype.card J+1)^3*κ) := by
  unfold rate at hΔ
  have hroom : t*(p-1)*a+a+η ≤ D := by omega
  obtain ⟨c,hdeg,hstep⟩ := graded_iterate hc win ha hg hroom
  have hfin := graded_finish hc win hg (Nat.add_le_add_right hdeg a)
    (show t*(p-1)*a+a ≤ 2*Δ by omega) hroom
  exact ⟨c,rank_final hfin hstep⟩

end TheoremP.Graded
