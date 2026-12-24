module

public import TheoremP.D9PartnerTape

@[expose] public section

/-!
# Reading the two class answer bits

The two flags for an actual answer are its seed-edge membership and
its positive-bit membership. They use the same within-block ordering as
the partner digits. The chronological order of the blocks is unchanged.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching

variable {M N a : ℕ}

def flags (Eset U : Finset (E M N)) (e : E M N) : Fin 4 :=
  if e ∈ Eset then (if e ∈ U then 3 else 2) else (if e ∈ U then 1 else 0)

def classFlags (Eset U T : Finset (E M N)) (C : Finset (Vtx M N)) (i : Fin a) : Fin 4 :=
  match C.toList[i.val]? with
  | none => 0
  | some w => match edgeAt T w with
    | none => 0
    | some e => flags Eset U e

def flaggedAnswers (p : Fin 4 → Prop) (A : Finset (E M N)) (C : Finset (Vtx M N))
    (bits : Fin a → Fin 4) :=
  A.filter fun e => ∃ i : Fin a, ∃ w, C.toList[i.val]? = some w ∧ At w e ∧ p (bits i)

theorem classFlags_read {T : Finset (E M N)} {C : Finset (Vtx M N)}
    (hT : IsMatching T) (hc : C.card = a) (Eset U V : Finset (E M N))
    (p : Fin 4 → Prop) (hp : ∀ e, p (flags Eset U e) ↔ e ∈ V) :
    flaggedAnswers p (classAnswers T C) C (classFlags (a := a) Eset U T C) =
      classAnswers T C ∩ V := by
  ext e
  rw [flaggedAnswers,mem_filter,mem_inter]
  apply and_congr_right
  intro he
  obtain ⟨he,w,hw,ha⟩ := mem_filter.mp he
  rw [← hp e]
  constructor
  · rintro ⟨i,v,hi,hv,h⟩
    simpa only [classFlags,hi,edgeAt_eq hT he hv] using h
  · intro h
    obtain ⟨j,hj,hjw⟩ := List.getElem_of_mem (mem_toList.mpr hw)
    have hja : j < a := by simpa [hc] using hj
    have hi : C.toList[j]? = some w := by rw [List.getElem?_eq_getElem hj,hjw]
    refine ⟨⟨j,hja⟩,w,hi,ha,?_⟩
    simpa only [classFlags,hi,edgeAt_eq hT he ha] using h

theorem classFlags_both {T : Finset (E M N)} {C : Finset (Vtx M N)}
    (hT : IsMatching T) (hc : C.card = a) (Eset U : Finset (E M N)) :
    let bits := classFlags (a := a) Eset U T C
    let A := classAnswers T C
    flaggedAnswers (fun v => v = 2 ∨ v = 3) A C bits = A ∩ Eset ∧
    flaggedAnswers (fun v => v = 1 ∨ v = 3) A C bits = A ∩ U := by
  constructor <;> apply classFlags_read hT hc <;> intro e <;>
    by_cases he : e ∈ Eset <;> by_cases hu : e ∈ U <;> simp [flags,he,hu]

end TheoremP.Mobius.Deferred

namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred

variable {m b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t

def flagsTape (Eset U T : Finset (E (m+b) m)) (fs : List Frm) :=
  fs.flatMap fun f => List.ofFn (classFlags (a := f.cs.length) Eset U T f.cs.toFinset)

lemma flagsTape_length (Eset U T : Finset (E (m+b) m)) (fs : List Frm) :
    (flagsTape Eset U T fs).length = (collect fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [flagsTape, collect, List.flatMap_cons, List.length_append, List.length_ofFn]
    exact congrArg (f.cs.length + ·) ih

theorem flagsTape_block (Eset U T : Finset (E (m+b) m))
    (pre fs : List Frm) (f : Frm) :
    (fun i : Fin f.cs.length =>
      (flagsTape Eset U T (pre ++ f::fs))[(collect pre).length+i.val]?.getD 0) =
      classFlags Eset U T f.cs.toFinset := by
  funext i
  rw [flagsTape,List.flatMap_append]
  change (flagsTape Eset U T pre ++ flagsTape Eset U T (f::fs))[(collect pre).length+i.val]?.getD 0 = _
  rw [List.getElem?_append_right (by rw [flagsTape_length]; omega),
    flagsTape_length,Nat.add_sub_cancel_left,flagsTape,List.flatMap_cons,
    List.getElem?_append_left (by rw [List.length_ofFn];omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),List.getElem_ofFn]
  rfl

end TheoremP.Mobius.Stage.ClassFrame
