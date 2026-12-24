module

public import TheoremP.D9ClassRemainder
public import TheoremP.D9Half

@[expose] public section

/-!
# Dyadic class masses and degrees on the sampling event

This file relates the actual class map in `D9Link` and `D9Half` to
`classRemainder_of_sampling`. The dyadic class mass is paid by counting
the two ends of each original edge. Restricted degrees are read from
the two halves of the good event.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light TheoremP.Light.Classes

variable {m n b : ℕ} {ι : Type}

namespace Charge

lemma nbr_card (G : Finset (E m n)) (x : Fin m) :
    (TheoremP.Light.nbr G x univ).card = (G.filter fun e => e.1 = x).card := by
  apply card_bij (fun y _ => (x,y))
  · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
  · intro y _ z _ h; exact (Prod.mk.inj h).2
  · rintro ⟨z,y⟩ h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    change z = x at hx
    subst z
    exact ⟨y, mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma nbc_card (G : Finset (E m n)) (y : Fin n) :
    (nbc G y univ).card = (G.filter fun e => e.2 = y).card := by
  apply card_bij (fun x _ => (x,y))
  · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
  · intro x _ z _ h; exact (Prod.mk.inj h).1
  · rintro ⟨x,z⟩ h
    obtain ⟨h,hy⟩ := mem_filter.mp h
    change z = y at hy
    subst z
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma at_row (G : Finset (E m n)) (x : Fin m) :
    G.filter (At (.inl x)) = G.filter (fun e => e.1 = x) := by ext e; simp [At]

lemma at_col (G : Finset (E m n)) (y : Fin n) :
    G.filter (At (.inr y)) = G.filter (fun e => e.2 = y) := by ext e; simp [At]

lemma sum_degree (G : Finset (E m n)) :
    ∑ w : Vtx m n, ((G.filter (At w)).card : ℝ) = 2 * G.card := by
  rw [Fintype.sum_sum_type]
  have hr : ∑ x : Fin m, (G.filter (At (.inl x))).card = G.card := by
    simp_rw [at_row]
    exact (card_eq_sum_card_fiberwise (s := G) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)).symm
  have hc : ∑ y : Fin n, (G.filter (At (.inr y))).card = G.card := by
    simp_rw [at_col]
    exact (card_eq_sum_card_fiberwise (s := G) (t := univ) (f := Prod.snd)
      (fun _ _ => mem_univ _)).symm
  rw [← Nat.cast_sum, ← Nat.cast_sum,hr,hc,two_mul]

lemma dyadic_lo {M D i : ℕ} (hd : 0 < D) (hi : Nat.log 2 (M / D) = i) :
    (1/2:ℝ)^i * M ≤ 2 * D := by
  have h : M / D < 2^(i+1) := by rw [← hi]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hh : M < 2^i * 2 * D := by rw [← pow_succ]; exact (Nat.div_lt_iff_lt_mul hd).mp h
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
  rw [← mul_assoc]
  exact_mod_cast hh.le

lemma dyadic_hi {M D i : ℕ} (hd : D ≤ M) (hi : Nat.log 2 (M / D) = i) :
    (D:ℝ) ≤ (1/2:ℝ)^i * M := by
  by_cases hz : D = 0
  · simp [hz]
  have h : 2^i ≤ M / D := by
    rw [← hi]
    exact Nat.pow_log_le_self 2 (Nat.div_pos hd (by omega)).ne'
  have hh := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp h
  rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity)]
  exact_mod_cast hh

lemma pop_cost (Jt : ι → Finset (E (m+b) m)) {θ : ℝ} (ht : 0 ≤ θ) (s : ι)
    (i : ℕ) (w : Vtx (m+b) m) (hw : w ∈ popO Jt θ s i) :
    (1/2:ℝ)^i * m ≤ 2 * ((Jt s).filter (At w)).card := by
  have hw := (mem_filter.mp hw).2
  cases w with
  | inl x =>
    simp only [clsO] at hw
    split_ifs at hw with hx
    have hd := ht.trans_lt (mem_filter.mp hx).2
    rw [nbr_card] at hd
    rw [at_row]
    exact dyadic_lo (by exact_mod_cast hd) (Option.some.inj hw)
  | inr y =>
    simp only [clsO] at hw
    split_ifs at hw with hy
    have hd := ht.trans_lt (mem_filter.mp hy).2
    rw [nbr_tr, nbc_card] at hd
    have h := dyadic_lo (by exact_mod_cast hd) (Option.some.inj hw)
    rw [at_col]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right m b :
      (m:ℝ) ≤ ((m+b:ℕ):ℝ)) (by positivity : 0 ≤ (1/2:ℝ)^i)).trans h

theorem population_bound (Jt : ι → Finset (E (m+b) m)) {θ : ℝ} (ht : 0 ≤ θ)
    (s : ι) (I : Finset ℕ) (t : ℕ) (hm : 0 < m)
    (hedge : (Jt s).card ≤ 4096 * t * m) :
    ∑ i ∈ I, (1/2:ℝ)^i * (popO Jt θ s i).card ≤ 16384 * t := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  rw [sum_mul]
  let cost := fun w => 2 * (((Jt s).filter (At w)).card : ℝ)
  calc
    _ ≤ ∑ i ∈ I, ∑ w ∈ popO Jt θ s i, cost w := by
      apply sum_le_sum
      intro i _
      have hc := sum_le_sum (s := popO Jt θ s i) (fun w hw => pop_cost Jt ht s i w hw)
      rw [sum_const, nsmul_eq_mul] at hc
      exact le_trans (by ring_nf; exact le_rfl) hc
    _ = ∑ w ∈ I.biUnion (popO Jt θ s), cost w := by
      exact (sum_biUnion (fun i _ j _ hij => popO_disjoint Jt θ s hij)).symm
    _ ≤ ∑ w, cost w := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
        unfold cost; positivity)
    _ ≤ _ := by
      unfold cost
      rw [← mul_sum, sum_degree]
      have h : ((Jt s).card : ℝ) ≤ 4096 * (t:ℝ) * m := by exact_mod_cast hedge
      linarith


lemma sample_cost {M D i a : ℕ} (hM : 0 < M) (hd : D ≤ M) (hi : Nat.log 2 (M/D) = i)
    (ha : a ≤ 2 * n) :
    4 * (((a:ℝ)/M) * D) ≤ 8 * (1/2:ℝ)^i * n := by
  have h1 : (a:ℝ) ≤ 2 * n := by exact_mod_cast ha
  calc
    _ ≤ 4 * (((a:ℝ)/M) * ((1/2:ℝ)^i * M)) := by
      gcongr
      exact dyadic_hi hd hi
    _ = 4 * (a:ℝ) * (1/2:ℝ)^i := by field_simp
    _ ≤ 4 * (2 * (n:ℝ)) * (1/2:ℝ)^i := by gcongr
    _ = _ := by ring

variable {hnm : n ≤ m} {Is : Finset ι} {Jt Lt : ι → Finset (E (m+b) m)}
    {𝒰 : Finset (Finset (E (m+b) m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n}

theorem sampled_class_degree
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hm : 0 < m) (hb : b ≤ n) {s : ι} (hs : s ∈ Is) {J : Term (n+b) n}
    (hr : J.C ⊆ ρ.residual (Jt s)) (w : Vtx (n+b) n) (i : ℕ)
    (hi : clsO Jt ((m:ℝ)/(2^51*t)) s (ρ.vertex w) = some i) :
    ((J.C.filter (At w)).card : ℝ) ≤ 8 * (1/2:ℝ)^i * n := by
  have good := (mem_goodΩ hρ).2
  simp only [SBad, SampleBad, ColBad, not_or, not_exists, not_and, not_le, pairOf] at good
  have hmemb (e : E (n+b) n) (he : e ∈ J.C) : (ρ.row e.1,ρ.col e.2) ∈ Jt s :=
    by change ρ.edge e ∈ Jt s; exact mem_preimage.mp (hr he)
  cases w with
  | inl x =>
    change clsO _ _ _ (.inl (ρ.row x)) = some i at hi
    simp only [clsO] at hi
    split_ifs at hi with hx
    have h := good.1.2.1 s hs (ρ.row x) hx
    have ha : (J.C.filter (At (.inl x))).card ≤
        (freeC ρ.fixed ∩ TheoremP.Light.nbr (Jt s) (ρ.row x) univ).card := by
      refine card_le_card_of_injOn (fun e => ρ.col e.2) ?_ ?_
      · intro e he
        obtain ⟨he,ha⟩ := mem_filter.mp he
        change e.1 = x at ha
        exact mem_inter.mpr ⟨mem_freeC.mpr (ρ.col_free _),
          mem_filter.mpr ⟨mem_univ _,by rw [← ha]; exact hmemb _ he⟩⟩
      · intro e he f hf heq
        exact Prod.ext (Eq.trans ((mem_filter.mp he).2 : e.1 = x)
          ((mem_filter.mp hf).2 : f.1 = x).symm) (ρ.col.injective heq)
    refine ((Nat.cast_le (α := ℝ)).mpr ha).trans (h.le.trans ?_)
    rw [card_univ, Fintype.card_fin, nbr_card]
    apply sample_cost hm _ (Option.some.inj hi) (by omega)
    rw [← nbr_card]
    simpa using (card_le_univ (TheoremP.Light.nbr (Jt s) (ρ.row x) univ))
  | inr y =>
    change clsO _ _ _ (.inr (ρ.col y)) = some i at hi
    simp only [clsO] at hi
    split_ifs at hi with hy
    have h := good.2.2 s hs (ρ.col y) hy
    have ha : (J.C.filter (At (.inr y))).card ≤
        (freeR ρ.fixed ∩ nbc (Jt s) (ρ.col y) univ).card := by
      refine card_le_card_of_injOn (fun e => ρ.row e.1) ?_ ?_
      · intro e he
        obtain ⟨he,ha⟩ := mem_filter.mp he
        change e.2 = y at ha
        exact mem_inter.mpr ⟨mem_freeR.mpr (ρ.row_free _),
          mem_filter.mpr ⟨mem_univ _,by rw [← ha]; exact hmemb _ he⟩⟩
      · intro e he f hf heq
        exact Prod.ext (ρ.row.injective heq) (Eq.trans ((mem_filter.mp he).2 : e.2 = y)
          ((mem_filter.mp hf).2 : f.2 = y).symm)
    refine ((Nat.cast_le (α := ℝ)).mpr ha).trans (h.le.trans ?_)
    rw [card_univ, Fintype.card_fin, nbc_card]
    apply sample_cost (by omega) _ (Option.some.inj hi) (by omega)
    rw [← nbc_card]
    simpa using (card_le_univ (nbc (Jt s) (ρ.col y) univ))

theorem sampled_low
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    {s : ι} (hs : s ∈ Is) {J : Term (n+b) n}
    (hr : J.C ⊆ ρ.residual (Jt s))
    (hL : ∀ e ∈ Jt s, clsO Jt ((m:ℝ)/(2^51*t)) s (.inl e.1) = none →
      clsO Jt ((m:ℝ)/(2^51*t)) s (.inr e.2) = none → e ∈ Lt s) :
    ((J.C.filter fun e =>
      clsO Jt ((m:ℝ)/(2^51*t)) s (ρ.vertex (.inl e.1)) = none ∧
      clsO Jt ((m:ℝ)/(2^51*t)) s (ρ.vertex (.inr e.2)) = none).card : ℝ)
      ≤ (n:ℝ)/2^14 := by
  have good := (mem_goodΩ hρ).2
  simp only [SBad, SampleBad, ColBad, not_or, not_exists, not_and, not_le, pairOf] at good
  refine le_trans ((Nat.cast_le (α := ℝ)).mpr ?_) (good.1.2.2.1 s hs).le
  refine card_le_card_of_injOn ρ.edge ?_ ρ.edge.injective.injOn
  intro e he
  obtain ⟨he, hr', hc⟩ := mem_filter.mp he
  exact mem_inter.mpr ⟨hL (ρ.edge e) (mem_preimage.mp (hr he)) hr' hc,
    mem_product.mpr ⟨mem_freeR.mpr (ρ.row_free _),mem_freeC.mpr (ρ.col_free _)⟩⟩

end Charge

/-- The actual MS class policy, on the good event. Each restricted diffuse
term must come from some sampled source, and the low graph must contain all
edges with two unclassed endpoints. -/
theorem classRemainder_MS {hnm : n ≤ m} {Is : Finset ι} {Jt Lt : ι → Finset (E (m+b) m)}
    {𝒰 : Finset (Finset (E (m+b) m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n}
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hm : 0 < m) (hb : b ≤ n) (ht : 0 < t)
    (fam : List (Term (n+b) n))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι)
    (hs : ∀ J ∈ fam, src ρ J ∈ Is)
    (hr : ∀ J ∈ fam, J.C ⊆ ρ.residual (Jt (src ρ J)))
    (hedge : ∀ s ∈ Is, (Jt s).card ≤ 4096 * t * m)
    (hL : ∀ s ∈ Is, ∀ e ∈ Jt s, clsO Jt ((m:ℝ)/(2^51*t)) s (.inl e.1) = none →
      clsO Jt ((m:ℝ)/(2^51*t)) s (.inr e.2) = none → e ∈ Lt s) :
    ClassRemainder fam (n/4096) (classQueryMS Jt src ((m:ℝ)/(2^51*t)) t ρ) := by
  let θ := (m:ℝ)/(2^51*t)
  let I := fun J => univ.image (fun w => (clsMS Jt src θ ρ J w).getD 0)
  have hq : classQueryMS Jt src θ t ρ = TheoremP.D9Classes.classQuery
      (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ)
      (fun J i => ((popO Jt θ (src ρ J) i).card : ℝ)) (1/4096) (2^24) t := by
    unfold classQueryMS
    norm_num
  change ClassRemainder fam _ (classQueryMS Jt src θ t ρ)
  rw [hq]
  refine classRemainder_of_sampling _ _ _ I le_rfl (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro J _ w i hi
    exact mem_image.mpr ⟨w, mem_univ _, by simp [hi]⟩
  · intro J _ i _; exact Nat.cast_nonneg _
  · intro J hj
    exact Charge.population_bound Jt (by unfold θ; positivity : 0 ≤ θ) (src ρ J) (I J) t hm
      (hedge _ (hs _ hj))
  · intro J hj w i hi
    exact Charge.sampled_class_degree hρ hm hb (hs J hj) (hr J hj) w i hi
  · intro J hj
    exact Charge.sampled_low hρ (hs J hj) (hr J hj) (hL _ (hs J hj))

end TheoremP.Mobius.Stage
