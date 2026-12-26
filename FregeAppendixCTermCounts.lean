module

public import TheoremP.LightSampling
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset
noncomputable section
namespace FregeAppendixC
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev SizedSet (X : Type) (k : ℕ) := {A : Finset X // A.card=k}

instance sizedFintype (X : Type) [Fintype X] (k : ℕ) : Fintype (SizedSet X k) := by
  unfold SizedSet
  infer_instance

theorem sizedCard (X : Type) [Fintype X] (k : ℕ) :
    Fintype.card (SizedSet X k) = (Fintype.card X).choose k := by
  let E : SizedSet X k ≃ ↥((univ : Finset X).powersetCard k) :=
    {toFun:=fun A=>⟨A.1,mem_powersetCard.mpr ⟨subset_univ _,A.2⟩⟩
     invFun:=fun A=>⟨A.1,(mem_powersetCard.mp A.2).2⟩
     left_inv:=by intro A; rfl
     right_inv:=by intro A; rfl}
  simpa [card_powersetCard] using Fintype.card_congr E

abbrev Half (X : Type) (M : ℕ) := SizedSet X M
instance halfFintype (X : Type) [Fintype X] (M : ℕ) : Fintype (Half X M) := by
  unfold Half
  infer_instance

def contains {X : Type} {M : ℕ} (x : X) (A : Half X M) : Prop := x ∈ A.1

/-- A specified column is in exactly half of the equally weighted half-sets. -/
theorem halfContainsCard {X : Type} [Fintype X] (M : ℕ)
    (hcard : Fintype.card X=2*M) (x : X) :
    2*((univ : Finset (Half X M)).filter (contains x)).card = Fintype.card (Half X M) := by
  let comp : Half X M → Half X M := fun A => ⟨A.1ᶜ,by
    rw [card_compl,hcard,A.2]
    omega⟩
  have hinv : ∀ A, comp (comp A)=A := by
    intro A
    apply Subtype.ext
    simp [comp]
  let G := (univ : Finset (Half X M)).filter (contains x)
  let H := (univ : Finset (Half X M)).filter (fun A=>¬contains x A)
  have hEq : G.card=H.card := by
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn (f:=comp)
      · intro A hA
        have h := (mem_filter.mp hA).2
        exact mem_filter.mpr ⟨mem_univ _,by simpa [contains,comp] using h⟩
      · intro A hA B hB h
        simpa [hinv] using congrArg comp h
    · apply Finset.card_le_card_of_injOn (f:=comp)
      · intro A hA
        have h := (mem_filter.mp hA).2
        exact mem_filter.mpr ⟨mem_univ _,by simpa [contains,comp] using h⟩
      · intro A hA B hB h
        simpa [hinv] using congrArg comp h
  have hs := Finset.card_filter_add_card_filter_not (s:=(univ : Finset (Half X M))) (contains x)
  change G.card+H.card=Fintype.card (Half X M) at hs
  change 2*G.card=_
  omega

def allowedFamilies {R C : Type} [Fintype R] [Fintype C] {M : ℕ}
    (I : Finset R) (f : R→C) : Finset (R→Half C M) :=
  univ.filter fun A => ∀ i∈I, contains (f i) (A i)

theorem allowedCount {R C : Type} [Fintype R] [Fintype C] {M : ℕ}
    (hcard : Fintype.card C=2*M) (f : R→C) (I : Finset R)
    (g : ℕ) (hg : 2*g = Fintype.card (Half C M)) :
    (allowedFamilies (M:=M) I f).card = g^I.card * (Fintype.card (Half C M))^(Fintype.card R-I.card) := by
  let A := allowedFamilies (M:=M) I f
  let T (i : R) := {S : Half C M // i∈I → contains (f i) S}
  let e : ↥A ≃ ((i:R)→T i) :=
    {toFun:=fun x i=>⟨x.1 i,(mem_filter.mp x.2).2 i⟩
     invFun:=fun x=>⟨fun i=>(x i).1,mem_filter.mpr ⟨mem_univ _,fun i=>(x i).2⟩⟩
     left_inv:=by intro A; apply Subtype.ext; funext i; rfl
     right_inv:=by intro A; funext i; apply Subtype.ext; rfl}
  have hT : ∀ i, Fintype.card (T i) = if i∈I then g else Fintype.card (Half C M) := by
    intro i
    by_cases hi : i∈I
    · let ei : T i ≃ ↥((univ : Finset (Half C M)).filter (contains (f i))) :=
        {toFun:=fun A=>⟨A.1,mem_filter.mpr ⟨mem_univ _,A.2 hi⟩⟩
         invFun:=fun A=>⟨A.1,fun _=>(mem_filter.mp A.2).2⟩
         left_inv:=by intro A; rfl
         right_inv:=by intro A; rfl}
      have hc := Fintype.card_congr ei
      have hh := halfContainsCard M hcard (f i)
      rw [Fintype.card_coe] at hc
      simp only [if_pos hi]
      omega
    · let ei : T i ≃ Half C M :=
        {toFun:=fun A=>A.1
         invFun:=fun A=>⟨A,fun h=> (hi h).elim⟩
         left_inv:=by intro A; rfl
         right_inv:=by intro A; rfl}
      simpa [hi] using Fintype.card_congr ei
  have h := Fintype.card_congr e
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_coe,hT] at h
  change A.card=_
  rw [h,Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter,Finset.filter_notMem_eq_sdiff,Finset.card_sdiff_of_subset
    (subset_univ I)]

abbrev RandomTerm (R C : Type) (w M : ℕ) := SizedSet R w × (R→Half C M)

def typeZero {R C : Type} {w M : ℕ} (F : Finset R) (f : R→C)
    (T : RandomTerm R C w M) : Prop :=
  T.1.1⊆F ∧ ∀ i∈T.1.1, contains (f i) (T.2 i)

def typeOneAt {R C : Type} [DecidableEq R] {w M : ℕ} (F : Finset R) (f : R→C) (r:R)
    (T : RandomTerm R C w M) : Prop :=
  T.1.1\F={r} ∧ ∀ i∈T.1.1∩F, contains (f i) (T.2 i)

theorem randomTermCard (R C : Type) [Fintype R] [Fintype C] (w M : ℕ) :
    Fintype.card (RandomTerm R C w M) =
      (Fintype.card R).choose w * (Fintype.card (Half C M))^(Fintype.card R) := by
  simp [RandomTerm,Fintype.card_prod,Fintype.card_fun,sizedCard]

theorem rowSubsetCount {R : Type} [Fintype R] (w : ℕ) (F : Finset R) :
    ((univ : Finset (SizedSet R w)).filter fun I=>I.1⊆F).card = F.card.choose w := by
  let A := (univ : Finset (SizedSet R w)).filter fun I=>I.1⊆F
  let E : ↥A ≃ ↥(F.powersetCard w) :=
    {toFun:=fun I=>⟨I.1.1,mem_powersetCard.mpr ⟨(mem_filter.mp I.2).2,I.1.2⟩⟩
     invFun:=fun I=>⟨⟨I.1,(mem_powersetCard.mp I.2).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp I.2).1⟩⟩
     left_inv:=by intro I; rfl
     right_inv:=by intro I; rfl}
  have h := Fintype.card_congr E
  simp only [Fintype.card_coe,card_powersetCard] at h
  exact h

theorem rowSingleCount {R : Type} [Fintype R] (w : ℕ) (F : Finset R) (r:R)
    (hw : 0<w) (hr : r∉F) :
    ((univ : Finset (SizedSet R w)).filter fun I=>I.1\F={r}).card = F.card.choose (w-1) := by
  let A := (univ : Finset (SizedSet R w)).filter fun I=>I.1\F={r}
  have hCard (I : ↥A) : (I.1.1∩F).card=w-1 := by
    have he:=card_sdiff_add_card_inter I.1.1 F
    rw [(mem_filter.mp I.2).2,card_singleton,I.1.2] at he
    omega
  have hEq (I : ↥A) : insert r (I.1.1∩F)=I.1.1 := by
    ext x
    have hd := (mem_filter.mp I.2).2
    constructor
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · have h : x∈I.1.1\F := by rw [hd]; simp
        exact (mem_sdiff.mp h).1
      · exact (mem_inter.mp hx).1
    · intro hx
      by_cases hf : x∈F
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx,hf⟩)
      · have h : x∈I.1.1\F := mem_sdiff.mpr ⟨hx,hf⟩
        rw [hd,mem_singleton] at h
        simp [h]
  have hN (J : ↥(F.powersetCard (w-1))) : r∉J.1 := fun h=>hr ((mem_powersetCard.mp J.2).1 h)
  have hI (J : ↥(F.powersetCard (w-1))) : (insert r J.1).card=w := by
    rw [card_insert_of_notMem (hN J),(mem_powersetCard.mp J.2).2]
    omega
  have hDiff (J : ↥(F.powersetCard (w-1))) : insert r J.1\F={r} := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,hn⟩
      rcases h with rfl|h
      · rfl
      · exact (hn ((mem_powersetCard.mp J.2).1 h)).elim
    · intro h
      subst x
      exact ⟨Or.inl rfl,hr⟩
  let E : ↥A ≃ ↥(F.powersetCard (w-1)) :=
    {toFun:=fun I=>⟨I.1.1∩F,mem_powersetCard.mpr ⟨inter_subset_right,hCard I⟩⟩
     invFun:=fun J=>⟨⟨insert r J.1,hI J⟩,mem_filter.mpr ⟨mem_univ _,hDiff J⟩⟩
     left_inv:=by intro I; apply Subtype.ext; apply Subtype.ext; exact hEq I
     right_inv:=by
       intro J; apply Subtype.ext
       ext x
       have hsub: J.1⊆F := (mem_powersetCard.mp J.2).1
       simp only [mem_inter,mem_insert]
       constructor
       · rintro ⟨h,hf⟩
         rcases h with rfl|h
         · exact (hr hf).elim
         · exact h
       · intro h; exact ⟨Or.inr h,hsub h⟩}
  have h := Fintype.card_congr E
  simp only [Fintype.card_coe,card_powersetCard] at h
  exact h

/-- Sum over the row-set component, keeping all unused-row half-set choices
in the product space. -/
theorem countTermsByRows {R C : Type} [Fintype R] [Fintype C] {w M : ℕ}
    (P : SizedSet R w→Prop) (J : SizedSet R w→Finset R) (f:R→C) :
    ((univ : Finset (RandomTerm R C w M)).filter
        fun T=>P T.1 ∧ ∀ i∈J T.1, contains (f i) (T.2 i)).card =
      ∑ I ∈ (univ : Finset (SizedSet R w)).filter P, (allowedFamilies (M:=M) (J I) f).card := by
  let A := (univ : Finset (RandomTerm R C w M)).filter
        fun T=>P T.1 ∧ ∀ i∈J T.1, contains (f i) (T.2 i)
  let B := ((univ : Finset (SizedSet R w)).filter P).sigma
      (fun I=>allowedFamilies (M:=M) (J I) f)
  let E : ↥A ≃ ↥B :=
    {toFun:=fun T=>⟨⟨T.1.1,T.1.2⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp T.2).2.1⟩,
       mem_filter.mpr ⟨mem_univ _,(mem_filter.mp T.2).2.2⟩⟩⟩
     invFun:=fun T=>⟨(T.1.1,T.1.2),mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp (mem_sigma.mp T.2).1).2,
        (mem_filter.mp (mem_sigma.mp T.2).2).2⟩⟩
     left_inv:=by intro T; apply Subtype.ext; rfl
     right_inv:=by intro T; apply Subtype.ext; cases T.1; rfl}
  have h := Fintype.card_congr E
  simp only [Fintype.card_coe] at h
  change A.card=_
  rw [h]
  unfold B
  rw [card_sigma]

theorem typeZeroCount {R C : Type} [Fintype R] [Fintype C] {w M : ℕ}
    (hcard : Fintype.card C=2*M) (F : Finset R) (f:R→C)
    (g : ℕ) (hg : 2*g=Fintype.card (Half C M)) :
    ((univ : Finset (RandomTerm R C w M)).filter (typeZero F f)).card =
      F.card.choose w * g^w * (Fintype.card (Half C M))^(Fintype.card R-w) := by
  have hf : (univ : Finset (RandomTerm R C w M)).filter (typeZero F f) =
      (univ : Finset (RandomTerm R C w M)).filter
        (fun T=>T.1.1⊆F ∧ ∀ i∈T.1.1,contains (f i) (T.2 i)) := by
    ext T
    simp [typeZero]
  calc
    _ = ((univ : Finset (RandomTerm R C w M)).filter
        (fun T=>T.1.1⊆F ∧ ∀ i∈T.1.1,contains (f i) (T.2 i))).card := congrArg Finset.card hf
    _ = ∑ I ∈ (univ : Finset (SizedSet R w)).filter (fun I=>I.1⊆F),
        (allowedFamilies (M:=M) I.1 f).card := by
      convert countTermsByRows (M:=M) (w:=w) (fun I=>I.1⊆F) (fun I=>I.1) f using 1
      · apply congrArg Finset.card
        ext T
        simp
      · apply sum_congr
        · ext I
          simp
        · intro I _
          apply congrArg Finset.card
          ext A
          simp [allowedFamilies]
    _ = ∑ _I ∈ (univ : Finset (SizedSet R w)).filter (fun I=>I.1⊆F),
        g^w * (Fintype.card (Half C M))^(Fintype.card R-w) := by
      apply sum_congr rfl
      intro I _
      have hI : I.1.card=w := I.2
      rw [allowedCount hcard f _ g hg,hI]
    _ = _ := by rw [sum_const,nsmul_eq_mul,rowSubsetCount]; simp [mul_comm,mul_left_comm,mul_assoc]

theorem typeOneAtCount {R C : Type} [Fintype R] [Fintype C] {w M : ℕ}
    (hcard : Fintype.card C=2*M) (F : Finset R) (f:R→C) (r:R)
    (hw:0<w) (hr:r∉F) (g : ℕ) (hg : 2*g=Fintype.card (Half C M)) :
    ((univ : Finset (RandomTerm R C w M)).filter (typeOneAt F f r)).card =
      F.card.choose (w-1) * g^(w-1) * (Fintype.card (Half C M))^(Fintype.card R-(w-1)) := by
  have hf : (univ : Finset (RandomTerm R C w M)).filter (typeOneAt F f r) =
      (univ : Finset (RandomTerm R C w M)).filter
        (fun T=>T.1.1\F={r} ∧ ∀ i∈T.1.1∩F,contains (f i) (T.2 i)) := by
    ext T
    simp [typeOneAt]
  have hc := countTermsByRows (M:=M) (w:=w) (fun I=>I.1\F={r}) (fun I=>I.1∩F) f
  rw [hf]
  have hc' : ((univ : Finset (RandomTerm R C w M)).filter
       (fun T=>T.1.1\F={r} ∧ ∀ i∈T.1.1∩F,contains (f i) (T.2 i))).card =
     ∑ I ∈ (univ : Finset (SizedSet R w)).filter (fun I=>I.1\F={r}),
       (allowedFamilies (M:=M) (I.1∩F) f).card := by
    convert hc using 1
    · apply congrArg Finset.card
      ext T
      simp
    · apply sum_congr
      · ext I
        simp
      · intro I _
        apply congrArg Finset.card
        ext A
        simp [allowedFamilies]
  rw [hc']
  have hI : ∀ I ∈ (univ : Finset (SizedSet R w)).filter (fun I=>I.1\F={r}),
      (I.1∩F).card=w-1 := by
    intro I hI
    have he := card_sdiff_add_card_inter I.1 F
    rw [(mem_filter.mp hI).2,card_singleton,I.2] at he
    omega
  calc
    _ = ∑ _I ∈ (univ : Finset (SizedSet R w)).filter (fun I=>I.1\F={r}),
        g^(w-1) * (Fintype.card (Half C M))^(Fintype.card R-(w-1)) := by
      apply sum_congr rfl
      intro I hI'
      rw [allowedCount hcard f _ g hg,hI I hI']
    _ = _ := by simp [rowSingleCount w F r hw hr]; ring

#print axioms halfContainsCard
#print axioms allowedCount
#print axioms typeZeroCount
#print axioms typeOneAtCount
end FregeAppendixC

