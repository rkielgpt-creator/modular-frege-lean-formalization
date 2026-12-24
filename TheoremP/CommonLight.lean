module

public import TheoremP.CommonPacking
public import TheoremP.CommonShared

@[expose] public section
/-!
Transport Light.common_board to the labelled intermediate matching board.
The heavy test is measured on the larger board, even after the second
matching. Relabelling takes both the heavy count and light mass exactly to
the quantities used in the switching argument.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded.Tail Switch Light
variable {a m n b t r : ℕ} {ι α β : Type}
set_option exponentiation.threshold 512

lemma prob_transport (s : Finset α) (u : Finset β) (hs : s.card = u.card)
    (P : α → Prop) (Q : β → Prop) (f : α → β) (hf : Function.Injective f)
    (he : ∀ x ∈ s, P x → f x ∈ u ∧ Q (f x)) :
    prob s P ≤ prob u Q := by
  rw [prob_count,prob_count,hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn f ?_ hf.injOn
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr (he x hx hp)

variable (ρ : Last a m b) (X : Finset (Fin (a+b))) (Y : Finset (Fin a))

def big (F : Finset (E (a+b) a)) : Finset (Vtx (m+b) m) :=
  (univ.filter (fun i => (m:ℝ) < ∑ y ∈ Y, weight F (ρ.row i) y)).disjSum
    (univ.filter (fun j => (m:ℝ) < ∑ x ∈ X, weight F x (ρ.col j)))

lemma big_eq (F : Finset (E (a+b) a)) :
    ((big ρ X Y F).card:ℝ) =
    heavy m X Y (weight F) (univ.map ρ.row) (univ.map ρ.col) := by
  rw [big,card_disjSum,heavy,sum_map,sum_map,card_filter,card_filter]
  simp [mark]

lemma small_edge (F : Finset (E (a+b) a)) (i : Fin (m+b)) (j : Fin m) :
    (i,j) ∈ light (big ρ X Y F) (ρ.residual F) ↔
      ((ρ.row i,ρ.col j) ∈ F ∧
        (∑ y ∈ Y, weight F (ρ.row i) y) ≤ m ∧
        (∑ x ∈ X, weight F x (ρ.col j)) ≤ m) := by
  rw [light,mem_filter,Restriction.residual,mem_preimage]
  apply and_congr_right
  intro _
  constructor
  · intro h
    constructor
    · exact le_of_not_gt fun he => h ⟨.inl i,inl_mem_disjSum.mpr
        (mem_filter.mpr ⟨mem_univ _,he⟩),rfl⟩
    · exact le_of_not_gt fun he => h ⟨.inr j,inr_mem_disjSum.mpr
        (mem_filter.mpr ⟨mem_univ _,he⟩),rfl⟩
  · rintro ⟨hr,hc⟩ ⟨w,hw,hat⟩
    cases w with
    | inl i' =>
      change i = i' at hat
      subst i'
      exact (not_lt_of_ge hr) (mem_filter.mp (inl_mem_disjSum.mp hw)).2
    | inr j' =>
      change j = j' at hat
      subst j'
      exact (not_lt_of_ge hc) (mem_filter.mp (inr_mem_disjSum.mp hw)).2

lemma small_mass (F : Finset (E (a+b) a)) (P : Ends m b) :
    (((light (big ρ X Y F) (ρ.residual F) ∩ P.1 ×ˢ P.2).card) : ℝ) =
      mass (Light.residual m X Y (weight F)) (P.1.map ρ.row) (P.2.map ρ.col) := by
  rw [← mass_eq,mass,mass,sum_map]
  apply sum_congr rfl
  intro i _
  rw [sum_map]
  apply sum_congr rfl
  intro j _
  simp only [weight,small_edge,Light.residual]
  split_ifs <;> grind

def push (P : Ends m b) : Ends a b := (P.1.map ρ.row, P.2.map ρ.col)

lemma push_injective : Function.Injective (push ρ) := by
  intro P Q h
  exact Prod.ext (map_injective ρ.row (congrArg Prod.fst h))
    (map_injective ρ.col (congrArg Prod.snd h))

lemma push_prob (hm : m = inner t n) (Z I : Finset ι) (hz : Z ⊆ I)
    (F : ι → Finset (E (a+b) a)) :
    prob (boards m n b) (bad n Z (fun i => big ρ X Y (F i)) (fun i => ρ.residual (F i))) ≤
    prob ((univ.map ρ.row).powersetCard (n+b) ×ˢ (univ.map ρ.col).powersetCard n)
      (lightBad t n I F X Y) := by
  apply prob_transport _ _ _ _ _ (push ρ) (push_injective ρ)
  · intro P hP hbad
    obtain ⟨hr,hc⟩ := mem_product.mp hP
    obtain ⟨hr,hr'⟩ := mem_powersetCard.mp hr
    obtain ⟨hc,hc'⟩ := mem_powersetCard.mp hc
    refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr hr,
      (card_map _).trans hr'⟩,mem_powersetCard.mpr ⟨map_subset_map.mpr hc,
      (card_map _).trans hc'⟩⟩,?_⟩
    obtain ⟨i,hi,h⟩ := hbad
    refine ⟨i,hz hi,?_⟩
    rw [← hm,show push ρ P = (P.1.map ρ.row, P.2.map ρ.col) from rfl]
    change (n:ℝ)/2^20 < mass _ (P.1.map ρ.row) (P.2.map ρ.col)
    rw [← small_mass,div_lt_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h
  · simp [boards,card_powersetCard]

/-- The entire intermediate-stage hypothesis for shared_restriction, derived
from the initial forbidden sets. The active set is filtered by *both* matchings. -/
theorem intermediate_restriction (ht : t = 6*(r+1)) (hn : 2^260*t^2 ≤ n)
    (hb : b ≤ n) (I : Finset ι) (hI : I.card ≤ 2^r)
    (F : ι → Finset (E (2*outer t n+b) (2*outer t n))) :
    ∃ (ρ : Last (2*outer t n) (inner t n) b)
      (H : ι → Finset (Vtx (inner t n+b) (inner t n))),
      let Z := I.filter (fun i => Disjoint (F i) ρ.fixed)
      (∀ i ∈ Z, (H i).card < 2^20*t) ∧
      prob (boards (inner t n) n b) (bad n Z H (fun i => ρ.residual (F i))) < 1/2 := by
  obtain ⟨G,X,Y,hres,hX,hY,P,hP,hgood⟩ := common_board ht hn hb I hI F univ univ
    (by simp) (by simp)
  obtain ⟨hG,_,hx,hy⟩ := restricts_match hres
  change X = (ends G).1 at hx
  change Y = (ends G).2 at hy
  obtain ⟨hu,hv⟩ := mem_product.mp hP
  obtain ⟨hu,hU⟩ := mem_powersetCard.mp hu
  obtain ⟨hv,hV⟩ := mem_powersetCard.mp hv
  have hu' : P.1 ⊆ (ends G).1 := hx ▸ hu
  have hv' : P.2 ⊆ (ends G).2 := hy ▸ hv
  have he : ((ends G).1 \ P.1).card = ((ends G).2 \ P.2).card := by
    rw [card_sdiff_of_subset hu',card_sdiff_of_subset hv',← hx,← hy]
    omega
  obtain ⟨ρ,hsub,hr,hc⟩ := pack hG hu' hv' he hU hV
  let Z := I.filter (fun i => Disjoint (F i) ρ.fixed)
  let Z₀ := I.filter (fun i => Disjoint (F i) G)
  have hz : Z ⊆ Z₀ := by
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hd.mono_right hsub⟩
  obtain ⟨hheavy,hlight⟩ := hgood
  refine ⟨ρ,fun i => big ρ X Y (F i),?_,?_⟩
  · intro i hi
    have h : ((big ρ X Y (F i)).card : ℝ) < 2^19*t := by
      rw [big_eq,hr,hc]
      exact lt_of_not_ge fun h => hheavy ⟨i,hz hi,h⟩
    have h' : (big ρ X Y (F i)).card < 2^19*t := by exact_mod_cast h
    exact h'.trans_le (Nat.mul_le_mul_right t (by norm_num))
  · have h := push_prob (n:=n) (t:=t) ρ X Y rfl Z Z₀ hz F
    rw [hr,hc] at h
    exact lt_of_le_of_lt h hlight


open Graded RankApprox

/-- From original forbidden sets to the shared space. In the result, the two
restrictions and surviving heavy sets are fixed before choosing the system.
The functions are exactly zero for all inactive or hit names. -/
theorem from_initial [Fintype ι] [LinearOrder ι]
    (p e D η : ℕ) [Fact p.Prime] (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^e)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ))
    (hb : b = p^e) (hn : n = 2*(16384*b*η^2)^2)
    (ht : t = 6*(r+1)) (hlarge : 2^260*t^2 ≤ n) (hμ : 4*mu p (2^20*t) ≤ D)
    (I : Finset ι) (F : ι → Finset (E (2*outer t n+b) (2*outer t n)))
    (hs : Fintype.card ι ≤ 2^r) (odd : ι → Finset ι) (β : ι → ι) :
    ∃ (K h κ : ℕ) (τ : Last (2*outer t n) (inner t n) b) (ρ : Last (inner t n) n b)
      (H : ι → Finset (Vtx (n+b) n)) (f : ι → Fn p (n+b) n),
      K+D ≤ n ∧ 100000*(2^r+1)^6*κ ≤ h ∧ IsMatching (τ.extend ρ.fixed) ∧
      (∀ i, (i ∈ I ∧ Disjoint (τ.extend ρ.fixed) (F i) ∧ (H i).card < 2^20*t ∧
         f i = allowed p (H i) (ρ.residual (τ.residual (F i)))) ∨
        (¬(i ∈ I ∧ Disjoint (τ.extend ρ.fixed) (F i)) ∧ f i = 0)) ∧
      ∀ {σ : Type} (S : System p σ (Space p n b)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) →
        (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧
          Shared S x W T (2^20*t) h f odd β := by
  have hbn : b ≤ n := by
    rw [hn]
    have h : b ≤ 16384*b*η^2 := by
      calc
        _ ≤ 16384*b := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    exact h.trans ((Nat.le_self_pow (by omega : 2 ≠ 0) _).trans (by omega))
  obtain ⟨τ,H,hH,hL⟩ := intermediate_restriction ht hlarge hbn I
    ((card_le_univ _).trans hs) F
  let Z := I.filter (fun i => Disjoint (F i) τ.fixed)
  let J := fun i => τ.residual (F i)
  obtain ⟨K,h,κ,ρ,hkd,hκ,_,hshared⟩ := shared_restriction p e D η hη hD hB hlog hS hb hn ht
    (m:=inner t n) rfl hμ Z H J hH hL hs odd β
  refine ⟨K,h,κ,τ,ρ,fun i => ρ.heavy (H i),fun i => ρ.pull (live p Z H J i),
    hkd,hκ,τ.matching ρ.valid,?_,hshared⟩
  intro i
  have he : (i ∈ Z ∧ Disjoint ρ.fixed (J i)) ↔ i ∈ I ∧ Disjoint (τ.extend ρ.fixed) (F i) := by
    simp only [Z,J,mem_filter,τ.avoid,and_assoc,disjoint_comm (a:=F i) (b:=τ.fixed)]
  have hp := live_pull Z H J p ρ i
  by_cases h : i ∈ Z ∧ Disjoint ρ.fixed (J i)
  · obtain ⟨hi,hd⟩ := he.mp h
    exact Or.inl ⟨hi,hd,lt_of_le_of_lt (ρ.heavy_le (H i)) (hH i h.1),hp.trans (ite_eq_left h)⟩
  · exact Or.inr ⟨mt he.mpr h,hp.trans (ite_eq_right h)⟩

end TheoremP.Mobius.Common
