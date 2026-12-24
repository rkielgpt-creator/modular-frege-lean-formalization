module

public import TheoremP.MobiusSelectors

@[expose] public section
/-! Expansion of a union of heavy-vertex conjunctions into a fixed DNF
before the final restriction. Positive sets use only incident allowed edges.
There is no bound on the number of terms. -/

noncomputable section
namespace TheoremP.Mobius
open Finset Matching Classical Switch
variable {m n p k : ℕ} {ι : Type} {M A J : Finset (E m n)} {H : Finset (Vtx m n)}

def light (H : Finset (Vtx m n)) (J : Finset (E m n)) : Finset (E m n) :=
  J.filter fun e => ¬ ∃ w ∈ H, At w e

def Piece (H : Finset (Vtx m n)) (J A : Finset (E m n)) : Prop :=
  IsMatching A ∧ Disjoint A J ∧ Hits A H ∧ ∀ e ∈ A, ∃ w ∈ H, At w e

lemma Piece.card_le (ha : Piece H J A) : A.card ≤ H.card := by
  let t (w : Vtx m n) := A.filter (At w)
  have h1 (w) : (t w).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    exact of_not_not fun hn => not_matching_of_at he hf he' hf' hn ha.1
  have h2 : A ⊆ H.biUnion t := by
    intro e he
    obtain ⟨w,hw,hat⟩ := ha.2.2.2 e he
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨he,hat⟩⟩
  calc
    _ ≤ (H.biUnion t).card := card_le_card h2
    _ ≤ ∑ w ∈ H, (t w).card := card_biUnion_le
    _ ≤ ∑ _ ∈ H, 1 := sum_le_sum (fun w _ => h1 w)
    _ = H.card := by simp

theorem piece_iff (hm : IsMatching M) :
    Disjoint M J ∧ Hits M H ↔
      ∃ A, Piece H J A ∧ A ⊆ M ∧ Disjoint (light H J) M := by
  constructor
  · rintro ⟨hd,hh⟩
    let t := M.filter fun e => ∃ w ∈ H, At w e
    have ht : t ⊆ M := filter_subset _ _
    refine ⟨t,⟨hm.mono ht,hd.mono_left ht,?_,fun _ he => (mem_filter.mp he).2⟩,
      ht,hd.symm.mono_left (filter_subset _ _)⟩
    intro w hw
    obtain ⟨e,he,hat⟩ := hh w hw
    exact ⟨e,mem_filter.mpr ⟨he,w,hw,hat⟩,hat⟩
  · rintro ⟨A,ha,hsub,hd⟩
    constructor
    · apply disjoint_left.mpr
      intro e he heJ
      by_cases ht : ∃ w ∈ H, At w e
      · obtain ⟨w,hw,hat⟩ := ht
        obtain ⟨a,haA,haw⟩ := ha.2.2.1 w hw
        have heq : e = a := of_not_not fun hn => not_matching_of_at he (hsub haA) hat haw hn hm
        exact disjoint_left.mp ha.2.1 (heq.symm ▸ haA) heJ
      · exact disjoint_left.mp hd (mem_filter.mpr ⟨heJ,ht⟩) he
    · intro w hw
      obtain ⟨e,he,hw'⟩ := ha.2.2.1 w hw
      exact ⟨e,hsub he,hw'⟩

abbrev Signed (m n : ℕ) := Finset (E m n) × Finset (E m n)
variable (I : Finset ι) (V : ι → Finset (Vtx m n)) (B : ι → Finset (E m n))

def terms : Finset (Signed m n) :=
  univ.filter fun t => ∃ i ∈ I, Piece (V i) (B i) t.1 ∧ t.2 = light (V i) (B i)

def presentation : DNF (E m n) (terms I V B).card where
  pos j := ((terms I V B).equivFin.symm j).val.1
  neg j := ((terms I V B).equivFin.symm j).val.2

lemma presentation_term (j : Fin (terms I V B).card) :
    ∃ i ∈ I, Piece (V i) (B i) ((presentation I V B).pos j) ∧
      (presentation I V B).neg j = light (V i) (B i) :=
  (mem_filter.mp ((terms I V B).equivFin.symm j).property).2

lemma presentation_width (hh : ∀ i ∈ I, (V i).card < k) (j : Fin (terms I V B).card) :
    ((presentation I V B).pos j).card < k := by
  obtain ⟨i,hi,ha,_⟩ := presentation_term I V B j
  exact ha.card_le.trans_lt (hh i hi)

theorem presentation_sat (hm : IsMatching M) :
    (∃ j, (presentation I V B).Sat j M) ↔
      ∃ i ∈ I, Disjoint M (B i) ∧ Hits M (V i) := by
  constructor
  · rintro ⟨j,hp,hn⟩
    obtain ⟨i,hi,ha,he⟩ := presentation_term I V B j
    rw [he] at hn
    exact ⟨i,hi,(piece_iff hm).mpr ⟨_,ha,hp,hn⟩⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨A,ha,hp,hn⟩ := (piece_iff hm).mp h
    let t : ↥(terms I V B) := ⟨(A,light (V i) (B i)),
      mem_filter.mpr ⟨mem_univ _,i,hi,ha,rfl⟩⟩
    refine ⟨(terms I V B).equivFin t,?_⟩
    unfold DNF.Sat presentation
    simp only [Equiv.symm_apply_apply]
    exact ⟨hp,hn⟩

theorem presentation_value [Fact p.Prime] (hm : IsMatching M) :
    (presentation I V B).value (ZMod p) M =
      anyFn I (fun i => allowed p (V i) (B i)) M := by
  have h : (∃ i ∈ I, allowed p (V i) (B i) M = 1) ↔
      ∃ i ∈ I, Disjoint M (B i) ∧ Hits M (V i) := by
    simp [allowed]
  simp only [DNF.value,anyFn,h,presentation_sat I V B hm]

end TheoremP.Mobius
