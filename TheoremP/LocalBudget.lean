module

public import TheoremP.LocalJoin

@[expose] public section
/-! Joint budget for the restriction argument. Early compression uses the
same window with a smaller terminal level, which may lie below η. -/
noncomputable section
namespace TheoremP.Graded.LocalGate
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p d r η Δ D H κ : ℕ} [Fact p.Prime] {σ V ι J : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  {E : System p σ V} {W Z : Submodule (ZMod p) V}

theorem shared_budget {m tests z tail : ℕ} (htail : 100*tail ≤ H) (hsmall : m ≤ 2^r)
    (hpos : 0 < H) (hκ : 100000*(2^r+1)^6*κ ≤ H) (hw : H ≤ 4*z)
    (h : 4^(6*(r+1))*tests ≤
      m*(2*3^(6*(r+1))*z + 4^(6*(r+1))*(100*(2^r+1)^4*κ))) :
    tail+tests+m*κ < z := by
  have hm : m ≤ (2^r+1)^6 := (hsmall.trans (Nat.le_add_right _ 1)).trans
    (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have hm4 : m*(2^r+1)^4 ≤ (2^r+1)^6 := by
    calc
      _ ≤ (2^r+1)*(2^r+1)^4 := Nat.mul_le_mul_right _ (by omega)
      _ = (2^r+1)^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hnum : 16*(m*(100*(2^r+1)^4*κ)+m*κ) ≤ 100000*(2^r+1)^6*κ := by
    rw [show 16*(m*(100*(2^r+1)^4*κ)+m*κ)=(1600*(m*(2^r+1)^4)+16*m)*κ by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have he := Nat.mul_le_mul_left (4^(6*(r+1)))
    (show 2*(tail+m*(100*(2^r+1)^4*κ)+m*κ) ≤ z by omega)
  have hc := Nat.mul_lt_mul_of_pos_right (contraction_budget r m hsmall) (show 0 < z by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=4^(6*(r+1)))
  linarith only [he,hc,h]

variable [Fintype J]

private lemma rank_final {t X Y w m k : ℕ}
    (step : Y ≤ X + m*k)
    (ih : 4^t * X ≤ 2*3^t*w + 4^t*(2*(m*(m*k)+m*k))) :
    4^t*Y ≤ 2*3^t*w + 4^t*(100*(m+1)^3*k) := by
  have cost : 2*(m*(m*k)+m*k)+m*k ≤ 100*(m+1)^3*k := by
    rw [show 2*(m*(m*k)+m*k)+m*k=(2*m^2+3*m)*k by ring]
    exact Nat.mul_le_mul_right _ (by
      linarith only [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3)])
  linarith only [ih,Nat.mul_le_mul_left (4^t) step,Nat.mul_le_mul_left (4^t) cost]

theorem early_shrink (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (g : J → Poly p σ) (a t Δ : ℕ) (ha : a ≤ η) (hg : ∀ j, (g j).totalDegree ≤ a)
    (haΔ : a ≤ Δ) (hΔ : rate p t * a ≤ Δ) (hroom : t*(p-1)*a+a+η ≤ D) :
    ∃ c : Fin t → J → ZMod p, 4^t * gap W (E.Bad g (approx g c) (2*Δ)) ≤
      2*3^t*finrank (ZMod p) W + 4^t*(100*(Fintype.card J+1)^3*κ) := by
  unfold rate at hΔ
  obtain ⟨c,hdeg,hstep⟩ := graded_iterate hc win ha hg hroom
  have hfin := graded_finish hc win hg (Nat.add_le_add_right hdeg a)
    (show t*(p-1)*a+a ≤ 2*Δ by omega) hroom
  exact ⟨c,rank_final hfin hstep⟩


theorem ordinary {t a : ℕ} {s : Finset ι} {B : ι → Poly p σ}
    (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (ha : a ≤ η) (hg : ∀ i ∈ s, (B i).totalDegree ≤ a)
    (ht : 1 ≤ t) (hΔ : rate p t * a ≤ Δ)
    (hroom : t*(p-1)*a+a+η ≤ D) :
    ∃ (x : Poly p σ) (C : Submodule (ZMod p) V),
      x.totalDegree ≤ Δ ∧ Boolean x ∧
      (∀ v ∈ C, JoinLaw E Δ s B x v) ∧
      4^t * gap W C ≤ 2*3^t*finrank (ZMod p) W + 4^t*(100*(s.card+1)^3*κ) := by
  let g : ↥s → Poly p σ := fun i => B i
  have hd (i : ↥s) : (g i).totalDegree ≤ a := hg i i.property
  have haΔ := (Nat.le_mul_of_pos_left a (positive ht p)).trans hΔ
  obtain ⟨c,hc'⟩ := early_shrink hc win g a t Δ ha hd haΔ hΔ hroom
  rw [Fintype.card_coe] at hc'
  refine ⟨1-approx g c,E.Bad g (approx g c) (2*Δ),
    deg_neg ((deg_approx c hd).trans hΔ),bool_neg (bool_prod (fun _ _ => bool_factor _)),?_,hc'⟩
  intro v hv
  refine ⟨?_,?_⟩
  · intro i hi
    rw [sub_sub_cancel]
    exact (Submodule.mem_iInf _).mp hv ⟨i,hi⟩
  · intro i z _ h
    exact ZeroAt.join (fun j => h _ j.property) hd ht hΔ c

/-- With one shared tail test, the ordinary per-gate budget suffices for all
resets and the complete rule induction. -/
theorem no_refutation [Fintype ι] (G : Net p σ ι d)
    (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (hΔ : 1 ≤ Δ) (hD : 16*Δ ≤ D)
    (hsmall : Fintype.card ι ≤ 2^r)
    (hκ : 100000*(2^r+1)^6*κ ≤ H)
    (M : Table G E Δ) (tail : 100 * gap W M.Shared ≤ H)
    (loc : ∀ i, 4^(6*(r+1))*gap W (M.Test i) ≤
      2*3^(6*(r+1))*finrank (ZMod p) W + 4^(6*(r+1))*(100*(2^r+1)^4*κ))
    {F : CNF σ} (hF : E.Input F) : ¬ Refutation G F := by
  have hall := sum_le_sum (s:=univ) (fun i _ => loc i)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hall
  obtain ⟨v,hv⟩ := terminal hc win M hΔ hD
    (shared_budget tail hsmall hc.pos hκ win.big hall)
  exact hv.sound hF

end TheoremP.Graded.LocalGate
