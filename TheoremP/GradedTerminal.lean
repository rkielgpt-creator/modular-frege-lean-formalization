module

public import TheoremP.GradedMax
public import TheoremP.GradedLogic

@[expose] public section

/-!
Impose a downward implication for the truth polynomial at each gate.
This allows every proof rule to start again at level 2Δ.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {E : System p σ V} {D η H κ : ℕ}
  {W Z : Submodule (ZMod p) V}

lemma reset_one (hc : Control E D η H κ) (hw : W ≤ E.A 0) {s : ℕ} (hs : s ≤ D)
    (f : Poly p σ) (hf : f.totalDegree ≤ s) :
    ∃ C : Submodule (ZMod p) V, gap W C ≤ κ ∧
      ∀ v ∈ C, ZeroAt E v D f → ZeroAt E v s f := by
  let X := (E.R D).comap (E.ev f)
  let B := (E.R s).comap (E.ev f)
  let Y := W ⊓ X
  have hY : gap Y B ≤ κ := by
    have hY' : Y.map (E.ev f) ≤ E.A s ⊓ E.R D := by
      rintro _ ⟨v,⟨hv,hx⟩,rfl⟩
      have hm := E.raiseA hf (hw hv)
      rw [zero_add] at hm
      exact ⟨hm,hx⟩
    have hh := Submodule.finrank_mono (Submodule.map_mono (f:=(E.R s).mkQ) hY')
    rw [← Submodule.map_comp] at hh
    change rk Y ((E.R s).mkQ.comp (E.ev f)) ≤ rk (E.A s ⊓ E.R D) (E.R s).mkQ at hh
    rw [rk_as_gap,rk_as_gap,ker_comp,Submodule.ker_mkQ] at hh
    exact hh.trans (hc.loss _ hs)
  obtain ⟨U,hu,hd,he⟩ := complement_in W X
  refine ⟨U ⊔ (Y ⊓ B),?_,?_⟩
  · have hdis : Disjoint U (Y ⊓ B) := hd.mono_right (inf_le_left.trans inf_le_right)
    have dim := finrank_sup_add_finrank_inf_eq U (Y ⊓ B)
    rw [hdis.eq_bot,finrank_bot] at dim
    have hu' : U ⊔ (Y ⊓ B) ≤ W :=
      sup_le hu (inf_le_left.trans inf_le_left)
    unfold gap at he hY ⊢
    rw [inf_eq_right.mpr hu']
    change finrank (ZMod p) U = finrank (ZMod p) W - finrank (ZMod p) Y at he
    omega
  · rintro v hv hx
    obtain ⟨u,hu,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    have hx' : u+b ∈ X := hx
    have hu' : u ∈ X := (Submodule.add_mem_iff_left _ hb.1.2).mp hx'
    have huz := Submodule.disjoint_def.mp hd u hu hu'
    rw [huz,zero_add]
    exact hb.2

variable [Fintype ι] {d t Δ : ℕ} {G : Net p σ ι d}

theorem terminal (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (M : Assignment G t Δ) (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) (hD : 16*Δ ≤ D)
    (hv : (∑ i, gap W (M.Test E i)) + Fintype.card ι * κ < finrank (ZMod p) W) :
    ∃ v, Witness M E D v := by
  classical
  have hreset (i : ι) := reset_one hc win.sub (show 2*Δ ≤ D by omega) (1-M.B i)
    ((deg_neg (M.deg i)).trans (by omega))
  choose C hC hCr using hreset
  let T := fun i => M.Test E i ⊓ C i
  have hbound : gap W (⨅ i ∈ univ, T i) < finrank (ZMod p) W := by
    apply lt_of_le_of_lt (gap_sum_le W univ T)
    have hstep (i : ι) : gap W (T i) ≤ gap W (M.Test E i) + κ :=
      (gap_inf_le _ _ _).trans (Nat.add_le_add_left (hC i) _)
    have hh := sum_le_sum (s:=univ) (fun i _ => hstep i)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
    exact hh.trans_lt hv
  have hne : W ⊓ (⨅ i ∈ univ, T i) ≠ ⊥ := by
    intro hz
    rw [gap,hz,finrank_bot,Nat.sub_zero] at hbound
    exact (lt_irrefl _ hbound)
  obtain ⟨v,⟨hw,hv⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hall (i : ι) : v ∈ T i :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv i) (mem_univ i)
  exact ⟨v,hΔ,ht,hD,win.sub hw,fun hr => hn (Submodule.disjoint_def.mp win.disj v hw hr),
    fun i => (hall i).1,fun i => hCr i _ (hall i).2⟩

end TheoremP.Graded
