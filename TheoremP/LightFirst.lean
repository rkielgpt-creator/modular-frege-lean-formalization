module

public import TheoremP.LightBoard

@[expose] public section
/-!
# A deterministic first restriction

A forbidden set remains dangerous only if many of its edges *still* survive.
The residual edge sets can only shrink. At each step choose a single edge
meeting at least the average number of currently dangerous forbidden sets.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical Real

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

/-- An ordered sequence of disjoint row-column choices. -/
inductive Restricts : Finset α → Finset β → ℕ → Finset (α × β) →
    Finset α → Finset β → Prop
| zero (X Y) : Restricts X Y 0 ∅ X Y
| next {X Y k H U V} (e : α × β) : e ∈ X ×ˢ Y →
    Restricts (X.erase e.1) (Y.erase e.2) k H U V →
    Restricts X Y (k+1) (insert e H) U V

lemma Restricts.sizes {X U : Finset α} {Y V : Finset β} {k H}
    (h : Restricts X Y k H U V) : U.card + k = X.card ∧ V.card + k = Y.card := by
  induction h with
  | zero => simp
  | @next X Y k H U V e he _ ih =>
    obtain ⟨hx,hy⟩ := mem_product.mp he
    rw [card_erase_of_mem hx,card_erase_of_mem hy] at ih
    have := card_pos.mpr (show X.Nonempty from ⟨_,hx⟩)
    have := card_pos.mpr (show Y.Nonempty from ⟨_,hy⟩)
    omega

variable (F : ι → Finset (α × β)) (L : ℝ)

def active (I : Finset ι) (X : Finset α) (Y : Finset β) :=
  I.filter fun i => L < ((F i ∩ X ×ˢ Y).card : ℝ)

def missed (I : Finset ι) (e : α × β) := I.filter fun i => e ∉ F i

lemma best_edge {I : Finset ι} {X : Finset α} {Y : Finset β} {B : ℝ}
    (hn : (X ×ˢ Y).Nonempty) (hB : ((X ×ˢ Y).card : ℝ) ≤ B) (hL : 0 ≤ L) :
    ∃ e ∈ X ×ˢ Y, ((missed F (active F L I X Y) e).card : ℝ) ≤
      (active F L I X Y).card * exp (-L/B) := by
  let T := X ×ˢ Y
  let A := active F L I X Y
  have ht : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hn
  have hb := ht.trans_le hB
  have hcount (i : ι) (hi : i ∈ A) :
      (↑(T.filter (fun e => e ∉ F i)).card : ℝ) ≤ T.card - L := by
    have hfe : T.filter (fun e => e ∈ F i) = F i ∩ T := by ext; simp [and_comm]
    have he := card_filter_add_card_filter_not (s:=T) (fun e => e ∈ F i)
    rw [hfe] at he
    have he' : ((F i ∩ T).card:ℝ) + (T.filter (fun e => e ∉ F i)).card = T.card :=
      by exact_mod_cast he
    have hlt : L < ((F i ∩ T).card : ℝ) := (mem_filter.mp hi).2
    linarith
  have sum_le : (∑ e ∈ T, ((missed F A e).card:ℝ)) ≤
      (T.card:ℝ) * (A.card * exp (-L/B)) := by
    calc
      _ = ∑ i ∈ A, (↑(T.filter (fun e => e ∉ F i)).card : ℝ) := by
        unfold missed
        simp_rw [card_filter,Nat.cast_sum]
        exact sum_comm
      _ ≤ ∑ _ ∈ A, ((T.card:ℝ) - L) := sum_le_sum hcount
      _ = (T.card:ℝ)*(A.card*(1-L/T.card)) := by
        rw [sum_const,nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        have h1 := div_le_div_of_nonneg_left hL ht hB
        have h2 : 1-L/(T.card:ℝ) ≤ exp (-L/B) := by
          have := add_one_le_exp (-L/B)
          rw [neg_div] at this ⊢
          linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) ht.le
  by_contra! h
  have hs := sum_lt_sum_of_nonempty hn h
  rw [sum_const,nsmul_eq_mul] at hs
  exact (not_lt_of_ge sum_le) hs

theorem greedy {I : Finset ι} {X : Finset α} {Y : Finset β} {B : ℝ}
    (k : ℕ) (hx : k ≤ X.card) (hy : k ≤ Y.card)
    (hB : ((X ×ˢ Y).card : ℝ) ≤ B) (hL : 0 ≤ L) :
    ∃ H U V, Restricts X Y k H U V ∧
      (↑((active F L I U V).filter (fun i => Disjoint (F i) H)).card:ℝ) ≤
        I.card * exp (k*(-L/B)) := by
  induction k generalizing I X Y with
  | zero =>
    refine ⟨∅,X,Y,.zero X Y,?_⟩
    simp only [Nat.cast_zero,zero_mul,exp_zero,mul_one]
    exact_mod_cast (card_filter_le _ _).trans (card_filter_le _ _)
  | succ k ih =>
    have hn : (X ×ˢ Y).Nonempty :=
      (card_pos.mp (by rw [card_product]; exact Nat.mul_pos (by omega) (by omega)))
    obtain ⟨e,he,hedge⟩ := best_edge F L (I:=I) hn hB hL
    obtain ⟨heX,heY⟩ := mem_product.mp he
    let X' := X.erase e.1
    let Y' := Y.erase e.2
    let I' := missed F (active F L I X Y) e
    have hX' : k ≤ X'.card := by unfold X'; rw [card_erase_of_mem heX]; omega
    have hY' : k ≤ Y'.card := by unfold Y'; rw [card_erase_of_mem heY]; omega
    have hB' : ((X' ×ˢ Y').card : ℝ) ≤ B :=
      (Nat.cast_le.mpr (card_le_card (product_subset_product (erase_subset _ _)
        (erase_subset _ _)))).trans hB
    obtain ⟨H,U,V,hr,hct⟩ := ih (I:=I') hX' hY' hB'
    refine ⟨insert e H,U,V,.next e he hr,?_⟩
    have hsub : ∀ {X : Finset α} {Y : Finset β} {n J U V},
        Restricts X Y n J U V → U ⊆ X ∧ V ⊆ Y := by
      intro X Y n J U V h
      induction h with
      | zero => exact ⟨Subset.rfl,Subset.rfl⟩
      | next _ _ _ hi =>
        exact ⟨hi.1.trans (erase_subset _ _),hi.2.trans (erase_subset _ _)⟩
    have hUV : U ×ˢ V ⊆ X ×ˢ Y :=
      product_subset_product ((hsub hr).1.trans (erase_subset _ _))
        ((hsub hr).2.trans (erase_subset _ _))
    have hi : (active F L I U V).filter (fun i => Disjoint (F i) (insert e H)) ⊆
        (active F L I' U V).filter (fun i => Disjoint (F i) H) := by
      intro i h
      obtain ⟨hm,hd⟩ := mem_filter.mp h
      obtain ⟨hi,hl⟩ := mem_filter.mp hm
      have hlg : L < ((F i ∩ X ×ˢ Y).card:ℝ) :=
        hl.trans_le (Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl hUV)))
      have hei : e ∉ F i := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hlg⟩,hei⟩,hl⟩,
        disjoint_of_subset_right (subset_insert _ _) hd⟩
    have hI : (I'.card:ℝ) ≤ I.card * exp (-L/B) :=
      hedge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (exp_pos _).le)
    refine (Nat.cast_le.mpr (card_le_card hi)).trans (hct.trans ?_)
    refine (mul_le_mul_of_nonneg_right hI (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← exp_add,Nat.cast_succ]
    ring_nf

theorem first_restriction {I : Finset ι} {X : Finset α} {Y : Finset β}
    {M t b : ℕ} (ht : 1 ≤ t) (hM : 0 < M) (hb : b ≤ M)
    (hX : X.card = 2*M + b) (hY : Y.card = 2*M)
    (hI : (I.card:ℝ) < exp (4*t:ℝ)) :
    ∃ H U V, Restricts X Y M H U V ∧ U.card = M+b ∧ V.card = M ∧
      ∀ i ∈ I, Disjoint (F i) H → (↑(F i ∩ U ×ˢ V).card : ℝ) ≤ 24*t*M := by
  have hB : ((X ×ˢ Y).card : ℝ) ≤ 6*(M:ℝ)^2 := by
    rw [card_product,hX,hY]
    exact_mod_cast (show (2*M+b)*(2*M) ≤ 6*M^2 by nlinarith)
  obtain ⟨H,U,V,hr,hh⟩ := greedy F (24*t*M) (I:=I) M (by omega) (by omega) hB (by positivity)
  obtain ⟨hu,hv⟩ := hr.sizes
  refine ⟨H,U,V,hr,by omega,by omega,?_⟩
  have he : (M:ℝ) * (-(24*t*M)/(6*(M:ℝ)^2)) = -(4*t) := by field_simp; ring
  rw [he,exp_neg,← div_eq_mul_inv] at hh
  have ht' := hh.trans_lt ((div_lt_one (exp_pos _)).mpr hI)
  intro i hi hd
  by_contra! h
  have hm := card_pos.mpr (show ((active F (24*t*M) I U V).filter
      (fun i => Disjoint (F i) H)).Nonempty from
    ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h⟩,hd⟩⟩)
  exact (not_le_of_gt ht') (by exact_mod_cast hm)

end TheoremP.Light
