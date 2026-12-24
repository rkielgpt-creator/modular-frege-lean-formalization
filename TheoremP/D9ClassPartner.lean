module

public import TheoremP.D9WordIdx
public import TheoremP.D9Partners

@[expose] public section

/-!
# Actual class answers from a recovered block of centers

The decoder knows a set of original center labels, while the query runs in
an order fixed on the restricted board. Write the partner fields in the
canonical order of the recovered set. Only positions inside this block
are permuted. This avoids any assumption that the unknown relabeling
preserves the query order.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching

variable {M N a d : ℕ}

/-- The opposite endpoint. -/
def mate : Vtx M N → E M N → Vtx M N
  | .inl _, e => .inr e.2
  | .inr _, e => .inl e.1

lemma mate_pair {w : Vtx M N} {e : E M N} (h : At w e) :
    pairEdge w (mate w e) = some e := by
  cases w with
  | inl x =>
    change e.1 = x at h
    subst x
    rfl
  | inr y =>
    change e.2 = y at h
    subst y
    rfl

lemma mate_at (w : Vtx M N) (e : E M N) : At (mate w e) e := by cases w <;> rfl

def ReadableCenters (R T : Finset (E M N)) (C : Finset (Vtx M N)) : Prop :=
  ∀ w ∈ C, ∃ e ∈ T, At w e ∧ Free R (mate w e)

/-- Exactly the actual answers at the recorded centers. -/
def classAnswers (T : Finset (E M N)) (C : Finset (Vtx M N)) :=
  T.filter fun e => ∃ w ∈ C, At w e

def classPartners (d : ℕ) [NeZero d] (R T : Finset (E M N)) (C : Finset (Vtx M N))
    (i : Fin a) : Fin d :=
  match C.toList[i.val]? with
  | none => 0
  | some w => match edgeAt T w with
    | none => 0
    | some e => partnerField.idx d R w (mate w e)

def readClassAnswers (R : Finset (E M N)) (C : Finset (Vtx M N))
    (digits : Fin a → Fin d) : Finset (E M N) :=
  univ.filter fun e => ∃ i : Fin a, ∃ w : Vtx M N, C.toList[i.val]? = some w ∧
    (partnerField.read R w (digits i)).bind (pairEdge w) = some e

private theorem class_digit [NeZero d] {R T : Finset (E M N)} {C : Finset (Vtx M N)}
    (hT : IsMatching T) (hs : ∀ w, (freeOpp R w).length ≤ d)
    {i : Fin a} {w : Vtx M N} {e : E M N}
    (hi : C.toList[i.val]? = some w) (he : e ∈ T) (ha : At w e) (hf : Free R (mate w e)) :
    (partnerField.read R w (classPartners d R T C i)).bind (pairEdge w) = some e := by
  simp only [classPartners, hi, edgeAt_eq hT he ha]
  rw [partnerField.read_idx (freeOpp_mem (mate_pair ha) hf) (hs w)]
  exact mate_pair ha

theorem classPartners_read [NeZero d] {R T : Finset (E M N)} {C : Finset (Vtx M N)}
    (hT : IsMatching T) (hs : ∀ w, (freeOpp R w).length ≤ d)
    (hc : C.card = a) (hr : ReadableCenters R T C) :
    readClassAnswers R C (classPartners (a := a) d R T C) = classAnswers T C := by
  ext e
  simp only [classAnswers,readClassAnswers, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,w,hi,h⟩
    have hw := mem_toList.mp (List.mem_of_getElem? hi)
    obtain ⟨f,hf,ha,hfree⟩ := hr w hw
    rw [class_digit (d := d) hT hs (i := i) hi hf ha hfree] at h
    rw [← Option.some.inj h]
    exact ⟨hf,w,hw,ha⟩
  · rintro ⟨he,w,hw,ha⟩
    obtain ⟨j,hj,h⟩ := List.getElem_of_mem (mem_toList.mpr hw)
    have hi : j < a := by simpa [hc] using hj
    obtain ⟨f,hf,hat,hfree⟩ := hr w hw
    have heq := at_unique' hT he hf ha hat
    subst f
    have h' : C.toList[j]? = some w := by rwa [List.getElem?_eq_getElem hj,Option.some.injEq]
    exact ⟨⟨j,hi⟩,w,h',class_digit hT hs (i := ⟨j,hi⟩) h' he ha hfree⟩

end TheoremP.Mobius.Deferred
