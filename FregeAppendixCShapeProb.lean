module

public import FregeAppendixCTermCounts
public import FregeAppendixCHalfSet
public import FregeAppendixCProbTools
public import FregeAppendixCCondition
public import TheoremP.LightProb
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

theorem uniformHalfSets {C : Type} [Fintype C] (M : ℕ) (P : Finset C→Prop) :
    prob (univ : Finset (Half C M)) (fun A=>P A.1) =
      prob ((univ : Finset C).powersetCard M) P := by
  apply prob_of_fibers _ _ (fun A : Half C M=>A.1)
    (fun A _=>mem_powersetCard.mpr ⟨subset_univ _,A.2⟩) (c:=1) (by decide)
  intro A hA
  let z : Half C M := ⟨A,(mem_powersetCard.mp hA).2⟩
  have hEq : ((univ : Finset (Half C M)).filter fun S=>S.1=A)={z} := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h; exact Subtype.ext h
    · rintro rfl; rfl
  calc
    _ = ({z}:Finset (Half C M)).card := by
      convert! congrArg Finset.card hEq using 1
      all_goals first | rfl | (apply congrArg Finset.card; ext x; simp)
    _ = 1 := card_singleton _

def shapeBad {R C : Type} [DecidableEq C] {w M : ℕ} (D1 D2 : Finset C)
    (T : RandomTerm R C w M) : Prop :=
  ∃ i∈T.1.1,M>4*(D1 \ (T.2 i).1).card ∨ 2*D2.card>5*(D2∩(T.2 i).1).card

theorem halfShapeProbability {C : Type} [Fintype C] (M n : ℕ)
    (hM:0<M) (hnM:n≤M) (hcard:Fintype.card C=2*M)
    (D1 D2:Finset C) (hD1:D1.card=M) (hD2:D2.card=n) :
    prob (univ : Finset (Half C M))
      (fun A=>M>4*(D1\A.1).card ∨ 2*D2.card>5*(D2∩A.1).card) ≤
      2*exp (-(n:ℝ)/2^15) := by
  have hTransfer := uniformHalfSets M (fun A=>M>4*(D1\A).card ∨ 2*D2.card>5*(D2∩A).card)
  have hTransfer' : prob (univ : Finset (Half C M)) (fun A=>M>4*(D1\A.1).card ∨ 2*D2.card>5*(D2∩A.1).card) =
      prob ((univ:Finset C).powersetCard M) (fun A=>M>4*(D1\A).card ∨ 2*D2.card>5*(D2∩A).card) := by
    convert! hTransfer using 1
    all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
  rw [hTransfer']
  have h1 :
      prob ((univ:Finset C).powersetCard M) (fun A=>M>4*(D1\A).card) ≤
        exp (-(n:ℝ)/2^15) := by
    refine (prob_mono (fun A hA hbad=>?_)).trans ((halfSetUpper M hM hcard D1).trans ?_)
    · have he := card_sdiff_add_card_inter D1 A
      rw [hD1,inter_comm D1 A] at he
      have h1 : (4:ℝ)*(D1\A).card < M := by exact_mod_cast hbad
      have h2 : ((D1\A).card:ℝ)+((A∩D1).card:ℝ)=M := by exact_mod_cast he
      rw [hD1]
      linarith
    · rw [hD1]
      apply exp_le_exp.mpr
      have hh : (n:ℝ)≤M := by exact_mod_cast hnM
      exact div_le_div_of_nonneg_right (neg_le_neg hh) (by positivity)
  have h2 :
      prob ((univ:Finset C).powersetCard M) (fun A=>2*D2.card>5*(D2∩A).card) ≤
        exp (-(n:ℝ)/2^15) := by
    rw [←hD2]
    refine (prob_mono (fun A hA hbad=>?_)).trans (halfSetLower M hM hcard D2)
    have hh : (5:ℝ)*((D2∩A).card:ℝ)<(2:ℝ)*D2.card := by exact_mod_cast hbad
    rw [inter_comm D2 A] at hh
    linarith
  exact (prob_or _ _ _).trans (by linarith)

theorem termShapeProbability {R C : Type} [Fintype R] [Fintype C] (w M n : ℕ)
    (hM:0<M) (hnM:n≤M) (hw:w≤Fintype.card R) (hcard:Fintype.card C=2*M)
    (D1 D2:Finset C) (hD1:D1.card=M) (hD2:D2.card=n) :
    prob (univ : Finset (RandomTerm R C w M)) (shapeBad D1 D2) ≤
      2*(w:ℝ)*exp (-(n:ℝ)/2^15) := by
  have hH : 0<Fintype.card (Half C M) := by
    unfold Half
    rw [sizedCard,hcard]
    exact Nat.choose_pos (by omega)
  let _ : Nonempty (Half C M) := Fintype.card_pos_iff.mp hH
  have hRows : 0<Fintype.card (SizedSet R w) := by rw [sizedCard]; exact Nat.choose_pos hw
  have hRowsR : 0<((univ : Finset (SizedSet R w)).card:ℝ) := by
    rw [card_univ]; exact_mod_cast hRows
  have hFamR : 0<((univ : Finset (R→Half C M)).card:ℝ) := by
    rw [card_univ,Fintype.card_fun]
    exact_mod_cast (pow_pos hH (Fintype.card R))
  have huniv : (univ : Finset (RandomTerm R C w M)) =
      (univ : Finset (SizedSet R w)) ×ˢ (univ : Finset (R→Half C M)) := by
    ext T; simp
  rw [huniv,prob_product _ _ _ hFamR]
  have hb : ∀ I : SizedSet R w,
      prob (univ : Finset (R→Half C M)) (fun f=>shapeBad D1 D2 (I,f)) ≤
        2*(w:ℝ)*exp (-(n:ℝ)/2^15) := by
    intro I
    unfold shapeBad
    refine (prob_union (univ : Finset (R→Half C M)) I.1
      (fun i f=>M>4*(D1\(f i).1).card∨2*D2.card>5*(D2∩(f i).1).card)).trans ?_
    calc
      _ ≤ ∑ _i∈I.1, 2*exp (-(n:ℝ)/2^15) := by
        apply sum_le_sum
        intro i _
        have hh := uniformEval i (fun A:Half C M=>M>4*(D1\A.1).card ∨ 2*D2.card>5*(D2∩A.1).card)
        calc
          _ = prob (univ : Finset (Half C M)) (fun A=>M>4*(D1\A.1).card ∨ 2*D2.card>5*(D2∩A.1).card) := by
            convert! hh using 1
            all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
          _ ≤ _ := halfShapeProbability M n hM hnM hcard D1 D2 hD1 hD2
      _ = _ := by simp [I.2,nsmul_eq_mul]; ring
  calc
    _ ≤ (∑ _I : SizedSet R w, 2*(w:ℝ)*exp (-(n:ℝ)/2^15))/(univ : Finset (SizedSet R w)).card := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun I _=>hb I) hRowsR.le
    _ = _ := by
      have hh : 0<((Fintype.card R).choose w:ℝ) := by exact_mod_cast Nat.choose_pos hw
      simp [nsmul_eq_mul] <;> field_simp [ne_of_gt hh]

/-- The union bound over the L independent terms of a list, not over all
unselected rows. This is precisely the size dependence needed in the
published restriction obstruction. -/
theorem listShapeProbability {R C : Type} [Fintype R] [Fintype C] (w M n L : ℕ)
    (hM:0<M) (hnM:n≤M) (hw:w≤Fintype.card R) (hcard:Fintype.card C=2*M)
    (D1 D2:Finset C) (hD1:D1.card=M) (hD2:D2.card=n) :
    prob (univ : Finset (Fin L→RandomTerm R C w M)) (fun f=>∃ i,shapeBad D1 D2 (f i)) ≤
      2*(L:ℝ)*w*exp (-(n:ℝ)/2^15) := by
  have hH : 0<Fintype.card (Half C M) := by
    unfold Half
    rw [sizedCard,hcard]
    exact Nat.choose_pos (by omega)
  have hR : 0<Fintype.card (SizedSet R w) := by rw [sizedCard]; exact Nat.choose_pos hw
  have hX : 0<Fintype.card (RandomTerm R C w M) := by
    rw [randomTermCard,←sizedCard]
    exact Nat.mul_pos hR (pow_pos hH _)
  let _ : Nonempty (RandomTerm R C w M) := Fintype.card_pos_iff.mp hX
  have h := prob_union (univ : Finset (Fin L→RandomTerm R C w M)) (univ : Finset (Fin L))
    (fun i f=>shapeBad D1 D2 (f i))
  have h' : prob (univ : Finset (Fin L→RandomTerm R C w M)) (fun f=>∃ i,shapeBad D1 D2 (f i)) ≤
      ∑ i:Fin L,prob (univ : Finset (Fin L→RandomTerm R C w M)) (fun f=>shapeBad D1 D2 (f i)) := by simpa using h
  refine h'.trans ?_
  calc
    _ ≤ ∑ _i:Fin L,2*(w:ℝ)*exp (-(n:ℝ)/2^15) := by
      apply sum_le_sum
      intro i _
      have hh := uniformEval (I:=Fin L) (X:=RandomTerm R C w M) i (shapeBad (R:=R) (w:=w) (M:=M) D1 D2)
      calc
        _ = prob (univ : Finset (RandomTerm R C w M)) (shapeBad D1 D2) := by
          convert! hh using 1
          all_goals first | rfl | exact probUnivCongr _ _ (fun _=>Iff.rfl) _ _
        _ ≤ _ := termShapeProbability (R:=R) (C:=C) w M n hM hnM hw hcard D1 D2 hD1 hD2
    _ = _ := by simp [nsmul_eq_mul]; ring

#print axioms termShapeProbability
#print axioms listShapeProbability
end FregeAppendixC

