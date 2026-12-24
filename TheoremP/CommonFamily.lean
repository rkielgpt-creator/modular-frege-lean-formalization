module

public import TheoremP.CommonEndpoints

@[expose] public section
/-!
Instantiate the common support theorem on all bottom names and the actual
prefixes of the odd children. Live names range over Z. Other names give zero.
Pullback retains prefix positions and permits repeated references.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded.Tail Switch

variable {m n b p r k t D : ℕ} {ι : Type}

/-- The bad event counts the surviving edges of the original light part.
Keep the original heavy set throughout. -/
def bad (n : ℕ) (Z : Finset ι) (H : ι → Finset (Vtx (m+b) m))
    (J : ι → Finset (E (m+b) m)) (P : Ends m b) : Prop :=
  ∃ i ∈ Z, n < 2^20*(light (H i) (J i) ∩ P.1 ×ˢ P.2).card

def live (p : ℕ) (Z : Finset ι) (H : ι → Finset (Vtx (m+b) m))
    (J : ι → Finset (E (m+b) m)) (i : ι) : Fn p (m+b) m :=
  if i ∈ Z then allowed p (H i) (J i) else 0

variable (Z : Finset ι) (H : ι → Finset (Vtx (m+b) m)) (J : ι → Finset (E (m+b) m))

lemma negative_le (ρ : Last m n b) (hl : ¬bad n Z H J (ends ρ.fixed))
    (I : Finset ι) (a : Fin (terms (I ∩ Z) H J).card) :
    2^20 * ((presentation (I ∩ Z) H J).candidates IsMatching ρ.fixed a).card ≤ n := by
  obtain ⟨i,hi,_,he⟩ := presentation_term (I ∩ Z) H J a
  have h : 2^20*(light (H i) (J i) ∩ (ends ρ.fixed).1 ×ˢ (ends ρ.fixed).2).card ≤ n :=
    le_of_not_gt (fun hh => hl ⟨i,(mem_inter.mp hi).2,hh⟩)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h
  intro e he'
  obtain ⟨hn,hnf,hm⟩ := mem_filter.mp he'
  rw [he] at hn
  refine mem_inter.mpr ⟨hn,mem_product.mpr ⟨row_iff.mpr ?_,col_iff.mpr ?_⟩⟩
  · intro f hf hrow
    exact not_matching_of_at (mem_insert_of_mem hf) (mem_insert_self e ρ.fixed) hrow
      rfl (fun eq => hnf (eq ▸ hf)) hm
  · intro f hf hcol
    exact not_matching_of_at (mem_insert_of_mem hf) (mem_insert_self e ρ.fixed) hcol
      rfl (fun eq => hnf (eq ▸ hf)) hm

lemma live_pull (p : ℕ) (ρ : Last m n b) (i : ι) :
    ρ.pull (live p Z H J i) =
      if i ∈ Z ∧ Disjoint ρ.fixed (J i) then
        allowed p (ρ.heavy (H i)) (ρ.residual (J i)) else 0 := by
  by_cases hi : i ∈ Z
  · simp [live,hi,ρ.allowed_pull]
  · simp [live,hi]
    rfl

variable [Fact p.Prime]

lemma live_bit (i : ι) (M : Finset (E (m+b) m)) :
    live p Z H J i M = 0 ∨ live p Z H J i M = 1 := by
  unfold live
  split
  · unfold allowed
    split <;> simp
  · simp

lemma live_value (I : Finset ι) (M : Finset (E (m+b) m)) (hM : IsMatching M) :
    anyFn I (live p Z H J) M = (presentation (I ∩ Z) H J).value (ZMod p) M := by
  rw [presentation_value _ _ _ hM]
  have e : (∃ i ∈ I, live p Z H J i M = 1) ↔
      ∃ i ∈ I ∩ Z, allowed p (H i) (J i) M = 1 := by
    constructor
    · rintro ⟨i,hi,hh⟩
      by_cases hz : i ∈ Z
      · exact ⟨i,mem_inter.mpr ⟨hi,hz⟩,by simpa [live,hz] using hh⟩
      · simp [live,hz] at hh
    · rintro ⟨i,hi,hh⟩
      obtain ⟨hi,hz⟩ := mem_inter.mp hi
      exact ⟨i,hi,by simpa [live,hz] using hh⟩
  simp only [anyFn,e]

def Covers (F : Finset (Finset (E (n+b) n))) (k D : ℕ) (f : Fn p (n+b) n) : Prop :=
  ∀ T, IsMatching T → k ≤ T.card → T.card ≤ D → wt f T ≠ 0 → T ∈ F

theorem family (p : ℕ) [Fact p.Prime]
    (hb : b ≤ n) (hn : 1 ≤ n) (ht : t = 6*(r+1)) (hm : m = 2^40*t*n)
    (hh : ∀ i ∈ Z, (H i).card < 2^20*t)
    (hl : Light.prob (boards m n b) (bad n Z H J) < 1/2)
    (I : Finset (Finset ι)) (hc : I.card ≤ 2^r+(2^r)^2) (D : ℕ) :
    ∃ (ρ : Last m n b) (F : Finset (Finset (E (n+b) n))),
      ¬bad n Z H J (ends ρ.fixed) ∧ weightSum F ≤ 1/100 ∧
      (∀ T ∈ F, IsMatching T ∧ T.card ≤ D) ∧
      ∀ A ∈ I, Covers F (2^20*t) D (ρ.pull (anyFn A (live p Z H J))) := by
  have hmn : n ≤ m := by
    rw [hm]
    simpa using Nat.mul_le_mul_right n (show 1 ≤ 2^40*t by omega)
  obtain ⟨Ω,hΩ,hinj,hsize,hhalf,hlight⟩ := lift_half hmn _ hl
  obtain ⟨ρ,hρ,F,hw,hM,hcov⟩ := choose_support Ω hΩ hinj hsize hhalf hb hn ht hm I hc
    (fun A => anyFn A (live p Z H J)) (fun A => presentation (A ∩ Z) H J)
    (fun A _ => live_value Z H J A)
    (fun A _ a => (presentation_width (A ∩ Z) H J
      (fun i hi => hh i (mem_inter.mp hi).2) a).le)
    (fun ρ hρ A _ => negative_le Z H J ρ (hlight ρ hρ) A) D
  exact ⟨ρ,F,hlight ρ hρ,hw,hM,hcov⟩

section Prefix
variable [Fintype ι] [LinearOrder ι]

def groups (odd : ι → Finset ι) (β : ι → ι) : Finset (Finset ι) :=
  (univ.image (fun i => {i})) ∪
    ((univ ×ˢ univ).image (fun a => (upto (odd a.1) a.2).image β))

lemma group_bound (odd : ι → Finset ι) (β : ι → ι) (h : Fintype.card ι ≤ 2^r) :
    (groups odd β).card ≤ 2^r+(2^r)^2 := by
  unfold groups
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_)
    (card_image_le.trans ?_))
  · rwa [card_univ]
  · rw [card_product,card_univ,pow_two]
    exact Nat.mul_le_mul h h

/-- Both kinds of functions have one common support set. The index i in a
prefix is a child name. The map β need not be injective. -/
theorem prefixes (p : ℕ) [Fact p.Prime]
    (hb : b ≤ n) (hn : 1 ≤ n) (ht : t = 6*(r+1)) (hm : m = 2^40*t*n)
    (hh : ∀ i ∈ Z, (H i).card < 2^20*t)
    (hl : Light.prob (boards m n b) (bad n Z H J) < 1/2)
    (hs : Fintype.card ι ≤ 2^r) (odd : ι → Finset ι) (β : ι → ι) (D : ℕ) :
    ∃ (ρ : Last m n b) (F : Finset (Finset (E (n+b) n))),
      let f := fun i => ρ.pull (live p Z H J i)
      ¬bad n Z H J (ends ρ.fixed) ∧ weightSum F ≤ 1/100 ∧
      (∀ T ∈ F, IsMatching T ∧ T.card ≤ D) ∧
      (∀ i, Covers F (2^20*t) D (f i)) ∧
      ∀ a i, Covers F (2^20*t) D (anyFn (upto (odd a) i) (fun j => f (β j))) := by
  obtain ⟨ρ,F,hl',hw,hM,hcov⟩ := family Z H J p hb hn ht hm hh hl
    (groups odd β) (group_bound odd β hs) D
  refine ⟨ρ,F,hl',hw,hM,?_,?_⟩
  · intro i
    have h := hcov {i} (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    have he : anyFn {i} (live p Z H J) = live p Z H J i := by
      funext M
      rcases live_bit (p:=p) Z H J i M with e|e <;> simp [anyFn,e]
    rw [he] at h
    exact h
  · intro a i
    have h := hcov ((upto (odd a) i).image β)
      (mem_union_right _ (mem_image.mpr ⟨(a,i),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))
    have he : ρ.pull (anyFn ((upto (odd a) i).image β) (live p Z H J)) =
        anyFn (upto (odd a) i) (fun j => ρ.pull (live p Z H J (β j))) := by
      funext M
      simp [Restriction.pull,anyFn]
      congr 1
    rw [he] at h
    exact h

end Prefix
end TheoremP.Mobius.Common
