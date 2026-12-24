module

public import TheoremP.MobiusRestriction
public import TheoremP.SwitchMatching
public import TheoremP.TailFinal

@[expose] public section
/-!
A single restriction for many functions. The numerator counts only restrictions
in the chosen family. Its universal upper bound uses the size of the *whole*
matching layer, as in Switch.DNF.weighted_tail.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded.Tail Switch

variable {m n b p j r k D t : ℕ} {ι : Type}

abbrev Last (m n b : ℕ) := Restriction (m+b) m (n+b) n

/-- Only actual matching supports enter the common exceptional set. -/
def support (k D : ℕ) (f : Fn p (n+b) n) : Finset (Finset (E (n+b) n)) :=
  univ.filter fun T => IsMatching T ∧ k ≤ T.card ∧ T.card ≤ D ∧ wt f T ≠ 0

def slice (j : ℕ) (f : Fn p (n+b) n) : Finset (Finset (E (n+b) n)) :=
  univ.filter fun T => IsMatching T ∧ T.card = j ∧ wt f T ≠ 0

lemma support_bound (k D : ℕ) (f : Fn p (n+b) n) :
    weightSum (support k D f) ≤
      ∑ i ∈ range (D+1), ((slice (k+i) f).card : ℝ) * (3/(n:ℝ))^(k+i) := by
  have h : ∀ T ∈ support k D f, T.card-k ∈ range (D+1) := by
    intro T hT
    have h := (mem_filter.mp hT).2.2.2.1
    exact mem_range.mpr (by omega)
  rw [weightSum,← sum_fiberwise_of_maps_to (g := fun T => T.card-k) h]
  apply sum_le_sum
  intro i _
  let A := (support k D f).filter (fun T => T.card-k = i)
  have hs : A ⊆ slice (k+i) f := by
    intro T hT
    obtain ⟨hT,he⟩ := mem_filter.mp hT
    obtain ⟨hm,hk,_,hn⟩ := (mem_filter.mp hT).2
    exact mem_filter.mpr ⟨mem_univ _,hm,by omega,hn⟩
  calc
    _ = ∑ _ ∈ A, (3/(n:ℝ))^(k+i) := sum_congr rfl fun T hT => by
      rw [(mem_filter.mp (hs hT)).2.2.1]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

/-- A union may contain a matching more than once in the summed bound. -/
lemma weight_biUnion (I : Finset ι) (F : ι → Finset (Finset (E (n+b) n))) :
    weightSum (I.biUnion F) ≤ ∑ i ∈ I, weightSum (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [weightSum]
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h : weightSum (F i ∪ I.biUnion F) + weightSum (F i ∩ I.biUnion F) =
        weightSum (F i) + weightSum (I.biUnion F) := by
      unfold weightSum
      exact sum_union_inter
    have h0 : 0 ≤ weightSum (F i ∩ I.biUnion F) :=
      sum_nonneg (fun _ _ => by positivity)
    linarith only [h,h0,ih]

lemma coeff_congr (ρ : Last m n b) {f g : Fn p (m+b) m}
    (h : ∀ M, IsMatching M → f M = g M) {T : Finset (E (n+b) n)}
    (hm : IsMatching T) :
    wt (ρ.pull f) T = coeff g ρ.fixed (T.map ρ.edge) := by
  rw [← ρ.coeff_pull g]
  unfold wt coeff
  apply sum_congr rfl
  intro U hU
  rw [empty_union, Restriction.pull, Restriction.pull,
      h _ (ρ.matching (hm.mono (mem_powerset.mp hU)))]

/-- No multiplicity is lost by counting the pulled coefficients as
intermediate-board pairs, even for enumerations depending on the restriction. -/
theorem slice_count (Ω : Finset (Last m n b))
    (hinj : Set.InjOn (fun ρ : Last m n b => ρ.fixed) (Ω : Set _))
    (hsize : ∀ ρ ∈ Ω, ρ.fixed.card = m-n)
    {l : ℕ} (g : DNF (E (m+b) m) l) (f : Fn p (m+b) m)
    (hf : ∀ M, IsMatching M → f M = g.value (ZMod p) M)
    (hb : b ≤ n) (hn : 1 ≤ n) (ht : 1 ≤ t) (hm : m = 2^40*t*n)
    (hp : ∀ i, (g.pos i).card ≤ 2^20*t)
    (hneg : ∀ ρ ∈ Ω, ∀ i, 2^20*(g.candidates IsMatching ρ.fixed i).card ≤ n)
    (j : ℕ) :
    (∑ ρ ∈ Ω, ((slice j (ρ.pull f)).card : ℝ) * (3/(n:ℝ))^j) ≤
      (DNF.layer (m+b) m (m-n)).card * ((1:ℝ)/2^10)^j := by
  let Z := Ω.sigma (fun ρ => slice j (ρ.pull f))
  let mapPair : (Σ _ : Last m n b, Finset (E (n+b) n)) →
      Finset (E (m+b) m) × Finset (E (m+b) m) :=
    fun x => (x.1.fixed, x.2.map x.1.edge)
  have he : Set.InjOn mapPair ↑Z := by
    rintro ⟨ρ,U⟩ hU ⟨τ,V⟩ hV e
    have eq : ρ = τ := hinj (mem_sigma.mp hU).1 (mem_sigma.mp hV).1 (congrArg Prod.fst e)
    subst τ
    have : U = V := (mapEmbedding ρ.edge).injective (congrArg Prod.snd e)
    rw [this]
  let pairs := Z.image mapPair
  have hcard : pairs.card = ∑ ρ ∈ Ω, (slice j (ρ.pull f)).card :=
    (card_image_of_injOn he).trans (card_sigma _ _)
  rw [← sum_mul,← Nat.cast_sum,← hcard]
  apply g.weighted_tail (K:=ZMod p) (q:=n / 2^20) pairs hb hn ht hm _ _ _ hp _
    (Nat.mul_div_le _ _)
  · intro x hx
    obtain ⟨⟨ρ,U⟩,hU,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hc,hf'⟩ := (mem_filter.mp (mem_sigma.mp hU).2).2
    exact ⟨ρ.disjoint U,(card_map _).trans hc, (coeff_congr ρ hf hu) ▸ hf'⟩
  · intro x hx
    obtain ⟨⟨ρ,U⟩,hU,rfl⟩ := mem_image.mp hx
    exact ρ.matching (mem_filter.mp (mem_sigma.mp hU).2).2.1
  · intro x hx
    obtain ⟨⟨ρ,U⟩,hU,rfl⟩ := mem_image.mp hx
    exact hsize ρ (mem_sigma.mp hU).1
  · intro x hx i
    obtain ⟨⟨ρ,U⟩,hU,rfl⟩ := mem_image.mp hx
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2^20)).mpr
      (by rw [Nat.mul_comm]; exact hneg ρ (mem_sigma.mp hU).1 i)

lemma series (k D : ℕ) :
    (∑ i ∈ range (D+1), ((1:ℝ)/2^10)^(k+i)) ≤ 2/(2:ℝ)^k := by
  let a := (1:ℝ)/2^10
  have h : (∑ i ∈ range (D+1), a^i) ≤ 2 := by
    have h' := geom_sum_mul a (D+1)
    have h0 : 0 ≤ a^(D+1) := by unfold a; positivity
    unfold a at *
    linarith only [h',h0]
  simp_rw [pow_add]
  rw [← mul_sum]
  calc
    _ ≤ ((1:ℝ)/2^10)^k * 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ((1:ℝ)/2)^k * 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := by rw [div_pow,one_pow]; ring

lemma small (hs : k ≥ 2*r+10) {s : ℕ} (h : s ≤ 2^r+(2^r)^2) :
    (s : ℝ) * (2/(2:ℝ)^k) ≤ 1/200 := by
  have ha : 1 ≤ (2:ℕ)^r := Nat.two_pow_pos _
  have he : 400*s ≤ 2^k := by
    apply le_trans _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hs)
    rw [pow_add,Nat.mul_comm 2 r, pow_mul]
    nlinarith
  have he' : 400*(s:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast he
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [he']


/-- A uniform simultaneous restriction from any family accounting for at least
half of the intermediate matchings. The degree cutoff is arbitrary. -/
theorem choose_support (Ω : Finset (Last m n b))
    (hΩ : Ω.Nonempty)
    (hinj : Set.InjOn (fun ρ : Last m n b => ρ.fixed) (Ω : Set _))
    (hsize : ∀ ρ ∈ Ω, ρ.fixed.card = m-n)
    (hhalf : (DNF.layer (m+b) m (m-n)).card ≤ 2*Ω.card)
    (hb : b ≤ n) (hn : 1 ≤ n) (ht : t = 6*(r+1)) (hm : m = 2^40*t*n)
    (I : Finset ι) (hI : I.card ≤ 2^r+(2^r)^2)
    (f : ι → Fn p (m+b) m) {l : ι → ℕ} (g : ∀ i, DNF (E (m+b) m) (l i))
    (hf : ∀ i ∈ I, ∀ M, IsMatching M → f i M = (g i).value (ZMod p) M)
    (hp : ∀ i ∈ I, ∀ a, ((g i).pos a).card ≤ 2^20*t)
    (hneg : ∀ ρ ∈ Ω, ∀ i ∈ I, ∀ a, 2^20*((g i).candidates IsMatching ρ.fixed a).card ≤ n)
    (D : ℕ) :
    ∃ ρ ∈ Ω, ∃ F : Finset (Finset (E (n+b) n)),
      weightSum F ≤ 1/100 ∧ (∀ T ∈ F, IsMatching T ∧ T.card ≤ D) ∧
      ∀ i ∈ I, ∀ T, IsMatching T → 2^20*t ≤ T.card → T.card ≤ D →
        wt (ρ.pull (f i)) T ≠ 0 → T ∈ F := by
  let k := 2^20*t
  let L := (DNF.layer (m+b) m (m-n)).card
  let U (ρ : Last m n b) i := support k D (ρ.pull (f i))
  have one (i) (hi : i ∈ I) :
      (∑ ρ ∈ Ω, weightSum (U ρ i)) ≤ (L:ℝ)*(2/2^k) := by
    calc
      _ ≤ ∑ ρ ∈ Ω, ∑ j ∈ range (D+1),
          ((slice (k+j) (ρ.pull (f i))).card : ℝ) * (3/(n:ℝ))^(k+j) :=
        sum_le_sum (fun ρ _ => support_bound k D (ρ.pull (f i)))
      _ = ∑ j ∈ range (D+1), ∑ ρ ∈ Ω,
          ((slice (k+j) (ρ.pull (f i))).card : ℝ) * (3/(n:ℝ))^(k+j) := sum_comm
      _ ≤ ∑ j ∈ range (D+1), (L:ℝ) * ((1:ℝ)/2^10)^(k+j) := by
        apply sum_le_sum
        intro j _
        exact slice_count Ω hinj hsize (g i) (f i) (hf i hi) hb hn (by omega) hm
          (hp i hi) (fun ρ hρ => hneg ρ hρ i hi) (k+j)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (series k D) (by positivity)
  have av : (∑ ρ ∈ Ω, weightSum (I.biUnion (U ρ))) ≤ ∑ _ ∈ Ω, (1:ℝ)/100 := by
    calc
      _ ≤ ∑ ρ ∈ Ω, ∑ i ∈ I, weightSum (U ρ i) :=
        sum_le_sum fun ρ _ => weight_biUnion I (U ρ)
      _ = ∑ i ∈ I, ∑ ρ ∈ Ω, weightSum (U ρ i) := sum_comm
      _ ≤ ∑ _ ∈ I, (L:ℝ)*(2/2^k) := sum_le_sum one
      _ = (L:ℝ)*(I.card*(2/2^k)) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ (L:ℝ)*(1/200) :=
        mul_le_mul_of_nonneg_left (small (by unfold k; omega) hI) (by positivity)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hh : (L:ℝ) ≤ 2*Ω.card := by exact_mod_cast hhalf
        linarith only [hh]
  obtain ⟨ρ,hρ,hc⟩ := exists_le_of_sum_le hΩ av
  refine ⟨ρ,hρ,I.biUnion (U ρ),hc,?_,?_⟩
  · intro T hT
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
    obtain ⟨hm,_,hd,_⟩ := (mem_filter.mp hi).2
    exact ⟨hm,hd⟩
  · intro i hi T hM hk hD hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hM,hk,hD,hn⟩⟩

end TheoremP.Mobius.Common
