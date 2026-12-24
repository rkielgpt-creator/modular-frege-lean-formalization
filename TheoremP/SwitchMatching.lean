module

public import TheoremP.SwitchBound
public import TheoremP.Matching
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Weighted switching on the manuscript's rectangular matching board. -/
noncomputable section
open Finset Classical TheoremP.Matching
namespace TheoremP.Switch.DNF
variable {K : Type} [CommRing K] {m n b r l k q j : ℕ}

def layer (m n r : ℕ) : Finset (Finset (E m n)) :=
  univ.filter (fun X => IsMatching X ∧ X.card = r)

def freeChoices (X : Finset (E m n)) :=
  (univ \ X.image Prod.fst) ×ˢ (univ \ X.image Prod.snd)

lemma free_count {X : Finset (E m n)} (hx : IsMatching X) :
    (freeChoices X).card = (m-X.card)*(n-X.card) := by
  have hr : Set.InjOn Prod.fst (X : Set (E m n)) := by
    intro a ha c hc e
    exact Prod.ext e ((hx a ha c hc).mp e)
  have hc : Set.InjOn Prod.snd (X : Set (E m n)) := by
    intro a ha c hc e
    exact Prod.ext ((hx a ha c hc).mpr e) e
  rw [freeChoices,card_product,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
    card_image_of_injOn hr,card_image_of_injOn hc]

lemma erased_free {X : Finset (E m n)} (hx : IsMatching X) {e} (he : e ∈ X) :
    e ∈ freeChoices (X.erase e) := by
  refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  · rintro h
    obtain ⟨a,ha,h⟩ := mem_image.mp h
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact hne (Prod.ext h ((hx a ha e he).mp h))
  · rintro h
    obtain ⟨a,ha,h⟩ := mem_image.mp h
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact hne (Prod.ext ((hx a ha e he).mpr h) h)

theorem layer_step (m n r : ℕ) :
    (layer m n (r+1)).card*(r+1) ≤ (layer m n r).card*((m-r)*(n-r)) := by
  let f : (Σ _ : Finset (E m n), E m n) → (Σ _ : Finset (E m n), E m n) :=
    fun x => ⟨x.1.erase x.2,x.2⟩
  let s := (layer m n (r+1)).sigma id
  let t := (layer m n r).sigma freeChoices
  have access : Set.MapsTo f ↑s ↑t := by
    intro x hx
    obtain ⟨h,hx⟩ := mem_sigma.mp hx
    change x.2 ∈ x.1 at hx
    obtain ⟨hm,hc⟩ := (mem_filter.mp h).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hm.mono (erase_subset _ _),?_⟩,
      erased_free hm hx⟩
    change (x.1.erase x.2).card = r
    rw [card_erase_of_mem hx,hc,Nat.add_sub_cancel]
  have hinj : Set.InjOn f ↑s := by
    rintro ⟨X,e⟩ hx ⟨Y,d⟩ hy he
    have eq : e=d := congrArg (fun z => z.2) he
    subst d
    have h : X.erase e = Y.erase e := congrArg Sigma.fst he
    have h' := congrArg (insert e) h
    rw [insert_erase (show e ∈ X from (mem_sigma.mp hx).2),
        insert_erase (show e ∈ Y from (mem_sigma.mp hy).2)] at h'
    rw [h']
  have hh := card_le_card_of_injOn f access hinj
  unfold s t at hh
  rw [card_sigma,card_sigma] at hh
  calc
    _ = ∑ X ∈ layer m n (r+1), (id X).card := by
      rw [sum_congr rfl (fun X (h : X ∈ layer m n (r+1)) =>
        (show (id X).card = r+1 from (mem_filter.mp h).2.2)),sum_const,smul_eq_mul]
    _ ≤ _ := hh
    _ = _ := by
      have h (X) (hx : X ∈ layer m n r) : (freeChoices X).card = (m-r)*(n-r) := by
        obtain ⟨hm,hc⟩ := (mem_filter.mp hx).2
        rw [free_count hm,hc]
      rw [sum_congr rfl h,sum_const,smul_eq_mul]

lemma layer_rate (hb : b ≤ n) (hn : 2*n ≤ m) {A : ℝ} (ha : 0 ≤ A)
    (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A) (a : ℕ) :
    ((layer (m+b) m (m-n+a)).card : ℝ) ≤
      (layer (m+b) m (m-n)).card * A^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    let s := m-n+a
    have le : (m+b-s)*(m-s) ≤ 2*n*n := Nat.mul_le_mul (by unfold s; omega) (by unfold s; omega)
    have hr : (↑((m+b-s)*(m-s)) : ℝ) ≤ A*(↑(s+1) : ℝ) := by
      have hle : (↑((m+b-s)*(m-s)) : ℝ) ≤ 2*(n:ℝ)*n := by exact_mod_cast le
      have hm : (m:ℝ) ≤ 2*(↑(s+1) : ℝ) := by exact_mod_cast (show m ≤ 2*(s+1) by unfold s; omega)
      linarith only [hle,hA,mul_le_mul_of_nonneg_right hm ha]
    have hs : ((layer (m+b) m (s+1)).card : ℝ) * (↑(s+1) : ℝ) ≤
        (layer (m+b) m s).card * (↑((m+b-s)*(m-s)) : ℝ) := by
      exact_mod_cast layer_step (m+b) m s
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ha)
    apply le_of_mul_le_mul_right _ (show 0 < (↑(s+1) : ℝ) by positivity)
    rw [mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem matching_switch (g : DNF (E (m+b) m) l)
    (pairs : Finset (Finset (E (m+b) m) × Finset (E (m+b) m)))
    (hb : b ≤ n) (hn : 2*n ≤ m)
    (hpair : ∀ x ∈ pairs, Disjoint x.1 x.2 ∧ x.2.card = j ∧ coeff (g.value K) x.1 x.2 ≠ 0)
    (hfeas : ∀ x ∈ pairs, IsMatching (x.1 ∪ x.2))
    (hsize : ∀ x ∈ pairs, x.1.card = m-n)
    (hpos : ∀ i, (g.pos i).card ≤ k)
    (hneg : ∀ x ∈ pairs, ∀ i, (candidates g IsMatching x.1 i).card ≤ q)
    {A : ℝ} (ha : 0 ≤ A) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hcost : 0 < 2*((k:ℝ)*A+q)) :
    (pairs.card : ℝ) ≤ (layer (m+b) m (m-n)).card*(8*((k:ℝ)*A+q))^j :=
  weighted_switch g IsMatching (fun h hM => IsMatching.mono h hM)
    pairs (fun a => layer (m+b) m (m-n+a)) hpair hfeas hsize hpos hneg
    (fun _ _ hm hc => mem_filter.mpr ⟨mem_univ _,hm,hc⟩)
    (layer_rate hb hn ha hA) (by positivity) ha hcost

/-- The quantitative form of the weighted estimate at the parameters of the
unrestricted proof. A retained restriction can have at most n/2^20 free forbidden
edges in each DNF term. This bound is independent of the number of terms. -/
theorem weighted_tail (g : DNF (E (m+b) m) l)
    (pairs : Finset (Finset (E (m+b) m) × Finset (E (m+b) m)))
    (hb : b ≤ n) (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) (hm : m = 2^40*t*n)
    (hpair : ∀ x ∈ pairs, Disjoint x.1 x.2 ∧ x.2.card = j ∧ coeff (g.value K) x.1 x.2 ≠ 0)
    (hfeas : ∀ x ∈ pairs, IsMatching (x.1 ∪ x.2))
    (hsize : ∀ x ∈ pairs, x.1.card = m-n)
    (hpos : ∀ i, (g.pos i).card ≤ 2^20*t)
    (hneg : ∀ x ∈ pairs, ∀ i, (candidates g IsMatching x.1 i).card ≤ q)
    (hq : 2^20*q ≤ n) :
    (pairs.card : ℝ) * (3/(n:ℝ))^j ≤ (layer (m+b) m (m-n)).card * ((1:ℝ)/2^10)^j := by
  let A : ℝ := (n:ℝ) / (2^38 * (t:ℝ))
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < A := by unfold A; positivity
  have hq' : 2^20*(q:ℝ) ≤ (n:ℝ) := by exact_mod_cast hq
  have hmn : 2*n ≤ m := by rw [hm]; exact Nat.mul_le_mul_right _ (by omega)
  have hA : A*(2^38*(t:ℝ)) = n := div_mul_cancel₀ _ (by positivity)
  have hr : 4*(n:ℝ)^2 ≤ (m:ℝ)*A := by
    rw [hm]; push_cast
    linarith only [congrArg (fun x : ℝ => x*n) hA]
  have hbnd : 8*(((2^20*t:ℕ):ℝ)*A+q)*(3/(n:ℝ)) ≤ (1:ℝ)/2^10 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn').mpr
    push_cast
    linarith only [hA,hq',hn']
  have hs := matching_switch g pairs hb hmn hpair hfeas hsize hpos hneg ha.le hr (by positivity)
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (3/(n:ℝ))^j)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbnd j) (by positivity)

end TheoremP.Switch.DNF
