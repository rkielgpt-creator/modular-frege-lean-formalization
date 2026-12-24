module

public import TheoremP.GradedGates
public import TheoremP.GradedShrink
public import TheoremP.GradedTerminal

@[expose] public section

/-! A witness exists for every gate table within the graded size bound. -/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

private lemma contraction_budget (r m : ℕ) (hsmall : m ≤ 2^r) :
    4 * 3^(6*(r+1)) * m < 4^(6*(r+1)) := by
  have h := ModFrege.compare r
  have hpow : 4 * 3^(6*(r+1)) * (2^r)^2 < 4^(6*(r+1)) := by
    rw [show 6*(r+1)=3*(r+1)*2 by omega, pow_mul (3:ℕ), pow_mul (4:ℕ)]
    have hsq := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow] at hsq
    exact hsq
  have hl : m ≤ (2^r)^2 :=
    hsmall.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact (Nat.mul_le_mul_left _ hl).trans_lt hpow

private lemma error_budget {r m H κ w : ℕ} (hsmall : m ≤ 2^r)
    (hκ : 100000*(2^r+1)^6*κ ≤ H) (hw : H ≤ 4*w) :
    2*(m*(100*(m+1)^3*κ) + m*κ) ≤ w := by
  have hm : m ≤ 2^r+1 := by omega
  have hm1 : m+1 ≤ 2^r+1 := by omega
  have hm2 : m*(m+1)^3 ≤ (2^r+1)^6 := by
    calc
      _ ≤ (2^r+1)*(2^r+1)^3 := Nat.mul_le_mul hm (Nat.pow_le_pow_left hm1 3)
      _ = (2^r+1)^4 := by ring
      _ ≤ (2^r+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm3 : m ≤ (2^r+1)^6 := hm.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have hnum : 8*(m*(100*(m+1)^3*κ)+m*κ) ≤ 100000*(2^r+1)^6*κ := by
    rw [show 8*(m*(100*(m+1)^3*κ)+m*κ)=(800*(m*(m+1)^3)+8*m)*κ by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

private lemma full_budget {r m H κ w tests : ℕ} (hsmall : m ≤ 2^r)
    (hpos : 0 < H) (hκ : 100000*(2^r+1)^6*κ ≤ H) (hw : H ≤ 4*w)
    (h : 4^(6*(r+1))*tests ≤
      m*(2*3^(6*(r+1))*w + 4^(6*(r+1))*(100*(m+1)^3*κ))) :
    tests+m*κ < w := by
  have he := Nat.mul_le_mul_left (4^(6*(r+1))) (error_budget hsmall hκ hw)
  have hc := Nat.mul_lt_mul_of_pos_right (contraction_budget r m hsmall) (show 0 < w by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=4^(6*(r+1)))
  linarith only [he,hc,h]

variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] [Fintype ι] {E : System p σ V} {d H κ : ℕ}

theorem witness_of_small (G : Net p σ ι d) (hd : 1 ≤ d) (r : ℕ)
    (hsmall : Fintype.card ι ≤ 2^r)
    (hc : Control E (16*budget p (6*(r+1)) d) (budget p (6*(r+1)) (d-1)) H κ)
    (hκ : 100000*(2^r+1)^6*κ ≤ H) :
    ∃ (M : Assignment G (6*(r+1)) (budget p (6*(r+1)) d)) (v : V),
      Witness M E (16*budget p (6*(r+1)) d) v := by
  let t := 6*(r+1)
  let Δ := budget p t d
  let η := budget p t (d-1)
  have ht : 1 ≤ t := by unfold t; omega
  have hη : η ≤ Δ := budget_mono ht _ (Nat.sub_le _ _)
  obtain ⟨W,Z,win⟩ := makeWindow hc
  let T := 2*3^t*finrank (ZMod p) W + 4^t*(100*(Fintype.card ι+1)^3*κ)
  have sh {J : Type} [Fintype J] (g : J → Poly p σ) (a : ℕ)
      (ha : a ≤ η) (hg : ∀ j, (g j).totalDegree ≤ a)
      (hΔ : rate p t * a ≤ Δ) (hj : Fintype.card J ≤ Fintype.card ι) :
      ∃ c : Fin t → J → ZMod p, 4^t * gap W (E.Bad g (approx g c) (2*Δ)) ≤ T := by
    obtain ⟨c,hc'⟩ := shrink hc win g a t Δ ha hg ht hΔ hη le_rfl
    refine ⟨c,hc'.trans ?_⟩
    unfold T
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 3)))) _
  obtain ⟨M,hM⟩ := makeAssignment G hd ht sh
  have hall := sum_le_sum (s:=univ) (fun i _ => hM i)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hall
  exact ⟨M,terminal hc win M (budget_one ht _ _) ht le_rfl
    (full_budget hsmall hc.pos hκ win.big hall)⟩

end TheoremP.Graded
