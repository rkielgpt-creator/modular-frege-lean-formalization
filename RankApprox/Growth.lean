module

public import RankApprox.Core

/-! Independent finite-dimensional minimum-growth and rank selection argument.
Mathematical source: Mingkun Xiao, arXiv:2612.22450v1, Section 3.
Selection geometry is also developed in the CC-BY release's TheoremP.GradedSelect. -/

@[expose] public section
noncomputable section
namespace RankApprox
open MvPolynomial Module Submodule LinearMap Finset

variable {p : ℕ} [Fact p.Prime] {σ V J : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  {U W : Submodule (ZMod p) V} {D Δ : ℕ} {X : Action σ U D}

structure Minimum (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Prop where
  sub : W ≤ U
  ne : W ≠ ⊥
  upper : finrank (ZMod p) (expand X Δ W) ≤ 2 * finrank (ZMod p) W
  lower : ∀ Y ≤ U, finrank (ZMod p) (expand X Δ W) * finrank (ZMod p) Y ≤
    finrank (ZMod p) (expand X Δ Y) * finrank (ZMod p) W

theorem minimum_exists (X : Action σ U D) (Δ : ℕ) (hn : U ≠ ⊥)
    (hu : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U) :
    ∃ W, Minimum X Δ W := by
  classical
  let d := finrank (ZMod p) V
  let f (Y : Submodule (ZMod p) V) := (finrank (ZMod p) (expand X Δ Y), finrank (ZMod p) Y)
  let S := ((Finset.range (d+1)) ×ˢ (Finset.range (d+1))).filter fun x : ℕ×ℕ =>
    ∃ Y ≤ U, Y ≠ ⊥ ∧ f Y = x
  have hm (Y : Submodule (ZMod p) V) (hYU : Y ≤ U) (hnY : Y ≠ ⊥) : f Y ∈ S := by
    have a : (f Y).1 ≤ d := Submodule.finrank_le (expand X Δ Y)
    have b : (f Y).2 ≤ d := Submodule.finrank_le Y
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le a),
      Finset.mem_range.mpr (Nat.lt_succ_of_le b)⟩,Y,hYU,hnY,rfl⟩
  let q (z : ℕ×ℕ) : ℚ := z.1 / (z.2 : ℚ)
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image S q ⟨f U,hm U le_rfl hn⟩
  obtain ⟨W,hW,hWn,hf⟩ := (Finset.mem_filter.mp hz).2
  have hpos := positive_dim hWn
  have hl (Y : Submodule (ZMod p) V) (hYU : Y ≤ U) :
      finrank (ZMod p) (expand X Δ W) * finrank (ZMod p) Y ≤
        finrank (ZMod p) (expand X Δ Y) * finrank (ZMod p) W := by
    by_cases hY : Y = ⊥
    · subst Y
      rw [finrank_bot, mul_zero]
      exact Nat.zero_le _
    · have hq := hmin (f Y) (hm Y hYU hY)
      rw [← hf] at hq
      change (finrank (ZMod p) (expand X Δ W) : ℚ) / (finrank (ZMod p) W : ℚ) ≤
        (finrank (ZMod p) (expand X Δ Y) : ℚ) / (finrank (ZMod p) Y : ℚ) at hq
      have hy := positive_dim hY
      have hr := (div_le_div_iff₀ (show (0 : ℚ) < finrank (ZMod p) W by exact_mod_cast hpos)
        (show (0 : ℚ) < finrank (ZMod p) Y by exact_mod_cast hy)).mp hq
      exact_mod_cast hr
  have h1 := hl U le_rfl
  have h2 := Nat.mul_le_mul_right (finrank (ZMod p) W)
    ((Submodule.finrank_le (expand X Δ U)).trans hu)
  have h3 : finrank (ZMod p) (expand X Δ W) * finrank (ZMod p) U ≤
      (2 * finrank (ZMod p) W) * finrank (ZMod p) U := by
    apply h1.trans
    simpa [mul_assoc,mul_left_comm,mul_comm] using h2
  exact ⟨W,hW,hWn,Nat.le_of_mul_le_mul_right h3 (positive_dim hn),hl⟩

theorem Minimum.compare (h : Minimum X Δ W) (B : Submodule (ZMod p) V)
    (hc : expand X Δ (W ⊓ B) ≤ B) : gap (expand X Δ W) B ≤ 2 * gap W B := by
  let Z := expand X Δ W
  let Y := W ⊓ B
  have hY : Y ≤ U := inf_le_left.trans h.sub
  have hmin := h.lower Y hY
  have hcomp : expand X Δ Y ≤ Z ⊓ B := le_inf (expand_mono X Δ inf_le_left) hc
  have hd := Submodule.finrank_mono hcomp
  have hl : finrank (ZMod p) Z * finrank (ZMod p) Y ≤
      finrank (ZMod p) ↥(Z ⊓ B) * finrank (ZMod p) W :=
    hmin.trans (Nat.mul_le_mul_right _ hd)
  have hZ := h.upper
  have hp := positive_dim h.ne
  have hy := Submodule.finrank_mono (show Y ≤ W from inf_le_left)
  have hz := Submodule.finrank_mono (show Z ⊓ B ≤ Z from inf_le_left)
  change finrank (ZMod p) Z - finrank (ZMod p) ↥(Z ⊓ B) ≤
    2 * (finrank (ZMod p) W - finrank (ZMod p) Y)
  let z := finrank (ZMod p) Z; let w := finrank (ZMod p) W
  let y := finrank (ZMod p) Y; let k := finrank (ZMod p) ↥(Z ⊓ B)
  change z*y ≤ k*w at hl
  change z ≤ 2*w at hZ
  change 0 < w at hp
  change y ≤ w at hy
  change k ≤ z at hz
  change z-k ≤ 2*(w-y)
  have hq : (z-k)*w ≤ z*(w-y) := by
    rw [Nat.sub_mul, Nat.mul_sub, mul_comm z w]
    omega
  have ht : z*(w-y) ≤ (2*(w-y))*w := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (w-y) hZ
  exact Nat.le_of_mul_le_mul_right (hq.trans ht) hp

theorem stable {g : J → RPoly σ p} {P : RPoly σ p} {a : ℕ}
    (hw : W ≤ U) (hg : ∀ i, (g i).totalDegree ≤ a)
    (hd : P.totalDegree+a+Δ ≤ D) :
    expand X Δ (W ⊓ errors X g P) ≤ errors X g P := by
  apply expand_le
  intro f hf v hv
  have hvU : v ∈ U := hw hv.1
  simp only [errors,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker] at hv ⊢
  intro i
  have hdeg := (totalDegree_mul P (g i)).trans (Nat.add_le_add_left (hg i) _)
  rw [X.swap _ _ (by omega) hvU, hv.2 i, map_zero]

theorem kernel_gain {T : Type} [AddCommGroup T] [Module (ZMod p) T] (F : V →ₗ[ZMod p] T)
    (Y Z B : Submodule (ZMod p) V) (hYZ : Y ≤ Z) (hK : Z ⊓ F.ker ≤ B) (hYB : Y ≤ B) :
    gap Z B + rk Y F ≤ rk Z F := by
  have he : Z ⊓ (B ⊓ F.ker) = Z ⊓ F.ker := by
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf hK inf_le_right))
  have h : gap Z (B ⊓ F.ker) = gap Z F.ker := by rw [gap, gap, he]
  rw [gap_step] at h
  rw [rk_as_gap, rk_as_gap, ← h]
  exact Nat.add_le_add_left (gap_mono (le_inf hYZ hYB)) _

theorem two_choices (Y : Submodule (ZMod p) V) (A G T : Module.End (ZMod p) V)
    (hfix : ∀ v ∈ Y, T (G v)=G v)
    (hkill : ∀ v ∈ Y, G v=0 → T (A v)=0) :
    2 * rk (Y ⊓ LinearMap.ker G) A + rk Y G ≤ rk Y A + rk Y (G+A) := by
  let B := (Y ⊓ ker G).map A
  have hB : B ≤ Y.map A ⊓ Y.map (G+A) := by
    rintro v ⟨x,⟨hx,hg⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,⟨x,hx,?_⟩⟩
    simp [LinearMap.add_apply, show G x = 0 from hg]
  have hI : Y.map G ⊓ B = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro v ⟨⟨x,hx,rfl⟩,⟨y,⟨hy,hg⟩,he⟩⟩
    rw [← hfix x hx, ← he]
    exact hkill y hy hg
  have hG : Y.map G ≤ Y.map A ⊔ Y.map (G+A) := by
    rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mem_sup.mpr ⟨-A x,neg_mem (mem_map.mpr ⟨x,hx,rfl⟩),
      (G+A) x, mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    rw [LinearMap.add_apply]; abel
  have hU : Y.map G ⊔ B ≤ Y.map A ⊔ Y.map (G+A) :=
    sup_le hG (hB.trans (inf_le_left.trans le_sup_left))
  have ha := Submodule.finrank_mono hB
  have hb := Submodule.finrank_mono hU
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (Y.map G) B
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (Y.map A) (Y.map (G+A))
  rw [hI, finrank_bot, add_zero] at hc
  unfold rk
  change 2 * finrank (ZMod p) B + _ ≤ _
  omega

theorem select_subset (s : Finset J) (Y : Submodule (ZMod p) V) (G T : J → Module.End (ZMod p) V)
    (hfix : ∀ i v, v ∈ Y → T i (G i v) = G i v)
    (hkill : ∀ i j v, v ∈ Y → G i v = 0 → T i (G j v) = 0) :
    ∃ t ⊆ s, gap Y (⨅ i ∈ s, ker (G i)) ≤ 2 * rk Y (∑ i ∈ t,G i) := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have he : (⨅ i ∈ (∅ : Finset J), ker (G i)) = ⊤ := top_unique (le_iInf fun i => le_iInf fun h => (notMem_empty i h).elim)
    refine ⟨∅,empty_subset _,?_⟩
    rw [he,gap,inf_top_eq,Nat.sub_self]
    simp
  | insert i s hi ih =>
    obtain ⟨t,ht,hb⟩ := ih (Y ⊓ ker (G i))
      (fun j v hv => hfix j v hv.1)
      (fun j k v hv hz => hkill j k v hv.1 hz)
    have h := two_choices Y (∑ j ∈ t,G j) (G i) (T i) (hfix i)
      (fun v hv hgv => by rw [LinearMap.sum_apply,map_sum]; exact Finset.sum_eq_zero (fun j _ => hkill i j v hv hgv))
    rw [Finset.iInf_insert,gap_step,← rk_as_gap]
    by_cases ht' : rk Y (∑ j ∈ t,G j) ≤ rk Y (G i+∑ j ∈ t,G j)
    · refine ⟨insert i t,insert_subset_insert i ht,?_⟩
      rw [sum_insert (fun h' => hi (ht h'))]
      omega
    · exact ⟨t,ht.trans (subset_insert _ _),by omega⟩

theorem retain [Fintype J] (Y : Submodule (ZMod p) V) (G T : J → Module.End (ZMod p) V)
    (hfix : ∀ i v, v ∈ Y → T i (G i v) = G i v)
    (hkill : ∀ i j v, v ∈ Y → G i v = 0 → T i (G j v) = 0)
    (hzero : ∀ v ∈ Y, (∀ i, G i v=0) → v=0) :
    ∃ t, finrank (ZMod p) Y ≤ 2 * rk Y (∑ i ∈ t,G i) := by
  classical
  obtain ⟨t,_,ht⟩ := select_subset (univ : Finset J) Y G T hfix hkill
  refine ⟨t,?_⟩
  have he : Y ⊓ (⨅ i ∈ (univ : Finset J), ker (G i)) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    refine hzero v hv.1 fun i => ?_
    have hle : (⨅ j ∈ (univ : Finset J), ker (G j)) ≤ ker (G i) :=
      (iInf_le (fun j => ⨅ _ : j ∈ (univ : Finset J), ker (G j)) i).trans
        (iInf_le (fun _ : i ∈ (univ : Finset J) => ker (G i)) (mem_univ i))
    exact hle hv.2
  rwa [gap, he, finrank_bot, Nat.sub_zero] at ht

end RankApprox
