module

public import TheoremP.CommonWeight
public import TheoremP.LightSelection

@[expose] public section
/-!
Lift the light endpoint majority to the matching layer. Independent row and
column relabellings give equal fibre sizes. One complete, fixed enumeration
of each free board suffices, so no enumeration factor enters the cost.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded.Tail Switch

variable {m n b : ℕ}

abbrev Ends (m b : ℕ) := Finset (Fin (m+b)) × Finset (Fin m)

def ends (X : Finset (E (m+b) m)) : Ends m b :=
  (univ \ X.image Prod.fst, univ \ X.image Prod.snd)

def boards (m n b : ℕ) : Finset (Ends m b) :=
  univ.powersetCard (n+b) ×ˢ univ.powersetCard n

abbrev allFixed (m n b : ℕ) := DNF.layer (m+b) m (m-n)

lemma has_fixed (m n b : ℕ) : (allFixed m n b).Nonempty := by
  let u := Fin.castLEEmb (show m-n ≤ m+b by omega)
  let v := Fin.castLEEmb (show m-n ≤ m by omega)
  refine ⟨footprint u v,mem_filter.mpr ⟨mem_univ _,?_,footprint_card _ _⟩⟩
  intro e he f hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  exact u.injective.eq_iff.trans v.injective.eq_iff.symm

lemma ends_mem (hm : n ≤ m) {X : Finset (E (m+b) m)} (hx : X ∈ allFixed m n b) :
    ends X ∈ boards m n b := by
  obtain ⟨h,hc⟩ := (mem_filter.mp hx).2
  have hr : Set.InjOn Prod.fst (X : Set (E (m+b) m)) := by
    intro a ha c hc' e
    exact Prod.ext e ((h a ha c hc').mp e)
  have hl : Set.InjOn Prod.snd (X : Set (E (m+b) m)) := by
    intro a ha c hc' e
    exact Prod.ext ((h a ha c hc').mpr e) e
  refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
    mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
  · rw [ends,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_image_of_injOn hr,hc]
    omega
  · rw [ends,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_image_of_injOn hl,hc]
    omega

lemma row_iff {X : Finset (E (m+b) m)} {i} :
    i ∈ (ends X).1 ↔ Free X (.inl i) := by
  simp [ends,Free,At]
  grind

lemma col_iff {X : Finset (E (m+b) m)} {j} :
    j ∈ (ends X).2 ↔ Free X (.inr j) := by
  simp [ends,Free,At]
  grind

def enumerate {α : Type} {s : Finset α} {a : ℕ} (h : s.card = a) : Fin a ↪ α :=
  (equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))

lemma enumerate_mem {α : Type} {s : Finset α} {a : ℕ} (h : s.card = a) (i : Fin a) :
    enumerate h i ∈ s := ((equivFinOfCardEq h).symm i).property

lemma enumerate_onto {α : Type} {s : Finset α} {a : ℕ} (h : s.card = a)
    {x} (hx : x ∈ s) : ∃ i, enumerate h i = x := by
  refine ⟨equivFinOfCardEq h ⟨x,hx⟩, ?_⟩
  exact congrArg Subtype.val ((equivFinOfCardEq h).symm_apply_apply ⟨x,hx⟩)

def asLast (hm : n ≤ m) {X : Finset (E (m+b) m)} (hx : X ∈ allFixed m n b) :
    Last m n b where
  fixed := X
  valid := (mem_filter.mp hx).2.1
  row := enumerate (mem_powersetCard.mp (mem_product.mp (ends_mem hm hx)).1).2
  col := enumerate (mem_powersetCard.mp (mem_product.mp (ends_mem hm hx)).2).2
  row_free i := row_iff.mp (enumerate_mem _ i)
  col_free j := col_iff.mp (enumerate_mem _ j)
  rows _ h := enumerate_onto _ (row_iff.mpr h)
  cols _ h := enumerate_onto _ (col_iff.mpr h)

lemma fibre_le {P Q : Ends m b} (hP : P ∈ boards m n b) (hQ : Q ∈ boards m n b) :
    ((allFixed m n b).filter (fun X => ends X = P)).card ≤
    ((allFixed m n b).filter (fun X => ends X = Q)).card := by
  obtain ⟨hr,hc⟩ := mem_product.mp hP
  obtain ⟨hr',hc'⟩ := mem_product.mp hQ
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_map_finset_eq P.1 Q.1
    ((mem_powersetCard.mp hr).2.trans (mem_powersetCard.mp hr').2.symm)
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_map_finset_eq P.2 Q.2
    ((mem_powersetCard.mp hc).2.trans (mem_powersetCard.mp hc').2.symm)
  let w := u.toEmbedding.prodMap v.toEmbedding
  refine card_le_card_of_injOn (Finset.map w) ?_ (mapEmbedding w).injective.injOn
  intro X hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨h,hcard⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,(card_map _).trans hcard⟩,?_⟩
  · intro e he' f hf'
    obtain ⟨e,heX,rfl⟩ := mem_map.mp he'
    obtain ⟨f,hfX,rfl⟩ := mem_map.mp hf'
    exact u.injective.eq_iff.trans ((h _ heX _ hfX).trans v.injective.eq_iff.symm)
  · rw [← he] at hu hv
    apply Prod.ext
    · rw [← hu]
      change univ \ (X.map w).image Prod.fst = (univ \ X.image Prod.fst).map u.toEmbedding
      rw [Finset.map_sdiff,map_univ_equiv,map_eq_image,map_eq_image,image_image,image_image]
      rfl
    · rw [← hv]
      change univ \ (X.map w).image Prod.snd = (univ \ X.image Prod.snd).map v.toEmbedding
      rw [Finset.map_sdiff,map_univ_equiv,map_eq_image,map_eq_image,image_image,image_image]
      rfl

lemma balanced {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hf : ∀ x ∈ s, f x ∈ t)
    (he : ∀ y ∈ t, ∀ z ∈ t, (s.filter (fun x => f x = y)).card ≤
                             (s.filter (fun x => f x = z)).card)
    (hs : s.Nonempty) (bad : β → Prop) (hp : Light.prob t bad < 1/2) :
    s.card < 2*(s.filter (fun x => ¬bad (f x))).card := by
  obtain ⟨x,hx⟩ := hs
  have ht := hf x hx
  let c := (s.filter (fun i => f i = f x)).card
  have hc : 0 < c := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have ht' : 0 < (t.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,ht⟩)
  rw [Light.prob_count, div_lt_iff₀ ht'] at hp
  have hb : 2*(t.filter bad).card < t.card := by
    have : 2*((t.filter bad).card : ℝ) < t.card := by linarith only [hp]
    exact_mod_cast this
  have count (q : β → Prop) :
      (s.filter (fun i => q (f i))).card = (t.filter q).card * c := by
    have hm : Set.MapsTo f ↑(s.filter (fun i => q (f i))) ↑(t.filter q) := by
      intro i hi
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hf i hi,hq⟩
    rw [card_eq_sum_card_fiberwise hm,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    obtain ⟨hy,hq⟩ := mem_filter.mp hy
    have hh : ((s.filter (fun i => q (f i))).filter (fun i => f i = y)) =
        (s.filter (fun i => f i = y)) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩
    rw [hh]
    exact le_antisymm (he y hy (f x) ht) (he (f x) ht y hy)
  have h1 : s.card = t.card*c := by simpa using count (fun _ => True)
  have h2 : 2*(s.filter (fun i => bad (f i))).card < s.card := by
    rw [count bad,h1,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hb hc
  have h3 := card_filter_add_card_filter_not (s:=s) (fun i => bad (f i))
  omega


/-- No factorial calculation or choice of a random enumeration is required. -/
theorem lift_half (hm : n ≤ m) (bad : Ends m b → Prop)
    (hp : Light.prob (boards m n b) bad < 1/2) :
    ∃ Ω : Finset (Last m n b), Ω.Nonempty ∧
      Set.InjOn (fun ρ : Last m n b => ρ.fixed) (Ω : Set _) ∧
      (∀ ρ ∈ Ω, ρ.fixed.card = m-n) ∧
      (allFixed m n b).card ≤ 2*Ω.card ∧
      ∀ ρ ∈ Ω, ¬bad (ends ρ.fixed) := by
  let A := (allFixed m n b).filter (fun X => ¬bad (ends X))
  have h : (allFixed m n b).card < 2*A.card :=
    balanced _ _ ends (fun _ => ends_mem hm) (fun _ hp _ hq => fibre_le hp hq)
      (has_fixed m n b) bad hp
  let a : ↥A → Last m n b := fun X => asLast hm (mem_filter.mp X.property).1
  have hi : Function.Injective a := by
    intro x y e
    exact Subtype.ext (congrArg Restriction.fixed e)
  let Ω := A.attach.image a
  have hc : Ω.card = A.card := (card_image_of_injective _ hi).trans card_attach
  refine ⟨Ω,card_pos.mp (by omega),?_,?_,by omega,?_⟩
  · intro ρ hρ τ hτ e
    obtain ⟨X,_,rfl⟩ := mem_image.mp hρ
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hτ
    exact congrArg a (Subtype.ext e)
  · intro ρ hρ
    obtain ⟨X,_,rfl⟩ := mem_image.mp hρ
    exact (mem_filter.mp (mem_filter.mp X.property).1).2.2
  · intro ρ hρ
    obtain ⟨X,_,rfl⟩ := mem_image.mp hρ
    exact (mem_filter.mp X.property).2

end TheoremP.Mobius.Common
