module

public import TheoremP.GradedWindow
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
A graded variant of Xiao's two choices and binary selection. The two images
are now allowed to intersect in a bounded number of directions.
-/
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V T J : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  [AddCommGroup T] [Module (ZMod p) T]

lemma graded_two (Y : Submodule (ZMod p) V) (A G : V →ₗ[ZMod p] T) (k : ℕ)
    (loss : finrank (ZMod p) ↥(Y.map G ⊓ (Y ⊓ ker G).map A) ≤ k) :
    2*rk (Y ⊓ ker G) A + rk Y G ≤ rk Y A + rk Y (G+A) + k := by
  let B := (Y ⊓ ker G).map A
  have hB : B ≤ Y.map A ⊓ Y.map (G+A) := by
    refine le_inf (map_mono inf_le_left) ?_
    rintro _ ⟨v,⟨hv,hg⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    rw [LinearMap.add_apply,show G v=0 from hg,zero_add]
  have hG : Y.map G ≤ Y.map A ⊔ Y.map (G+A) := by
    rintro _ ⟨v,hv,rfl⟩
    refine Submodule.mem_sup.mpr ⟨-(A v),neg_mem (mem_map.mpr ⟨v,hv,rfl⟩), (G+A) v,
      mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [LinearMap.add_apply]
    abel
  have hlo : Y.map G ⊔ B ≤ Y.map A ⊔ Y.map (G+A) :=
    sup_le hG ((hB.trans inf_le_left).trans le_sup_left)
  have h := finrank_sup_add_finrank_inf_eq (Y.map G) B
  have hi := Nat.add_le_add (Submodule.finrank_mono hlo) (Submodule.finrank_mono hB)
  rw [finrank_sup_add_finrank_inf_eq] at hi
  unfold rk
  change finrank (ZMod p) ↥(Y.map G ⊓ B) ≤ k at loss
  change 2 * finrank (ZMod p) B + _ ≤ _
  omega

theorem graded_select (s : Finset J) (W : Submodule (ZMod p) V)
    (G : J → V →ₗ[ZMod p] T) (k : ℕ)
    (loss : ∀ (Y : Submodule (ZMod p) V), Y ≤ W → ∀ (i : J) (t : Finset J),
      finrank (ZMod p) ↥(Y.map (G i) ⊓ (Y ⊓ ker (G i)).map (∑ j ∈ t, G j)) ≤ k) :
    ∃ t ⊆ s, gap W (⨅ i ∈ s, ker (G i)) ≤ 2*rk W (∑ i ∈ t, G i) + s.card*k := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    have he : (⨅ i ∈ (∅ : Finset J), ker (G i)) = ⊤ :=
      top_unique (le_iInf fun i => le_iInf fun h => (notMem_empty i h).elim)
    refine ⟨∅,empty_subset _,?_⟩
    rw [he,gap,inf_top_eq,Nat.sub_self]
    exact Nat.zero_le _
  | insert i s hi ih =>
    obtain ⟨t,ht,hr⟩ := ih (W ⊓ ker (G i)) (fun Y hY => loss Y (hY.trans inf_le_left))
    have h := graded_two W (∑ j ∈ t, G j) (G i) k (loss W le_rfl i t)
    rw [Finset.iInf_insert,gap_step,← rk_as_gap,card_insert_of_notMem hi,Nat.succ_mul]
    by_cases hl : rk W (∑ j ∈ t, G j) ≤ rk W (G i + ∑ j ∈ t, G j)
    · refine ⟨insert i t,insert_subset_insert i ht,?_⟩
      rw [sum_insert (fun hit => hi (ht hit))]
      omega
    · refine ⟨t,ht.trans (subset_insert _ _),?_⟩
      omega

variable {E : System p σ V} {D η H κ : ℕ}

lemma stack_loss [Fintype J] (hc : Control E D η H κ) {s : ℕ} (hs : s ≤ D)
    (Y : Submodule (ZMod p) (J → (V ⧸ E.R s)))
    (hy : ∀ y ∈ Y, ∀ i, ∃ v ∈ E.A s ⊓ E.R D, (E.R s).mkQ v = y i) :
    finrank (ZMod p) Y ≤ Fintype.card J * κ := by
  let T := (E.A s ⊓ E.R D).map (E.R s).mkQ
  have ht : finrank (ZMod p) T ≤ κ := by
    change rk (E.A s ⊓ E.R D) (E.R s).mkQ ≤ κ
    rw [rk_as_gap,Submodule.ker_mkQ]
    exact hc.loss s hs
  let F : (J → T) →ₗ[ZMod p] (J → (V ⧸ E.R s)) :=
    LinearMap.pi fun i => T.subtype.comp (LinearMap.proj i)
  have hle : Y ≤ LinearMap.range F := by
    intro y h
    exact ⟨fun i => ⟨y i, hy _ h i⟩,rfl⟩
  refine (Submodule.finrank_mono hle).trans (F.finrank_range_le.trans ?_)
  rw [Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left _ ht

end TheoremP.Graded
