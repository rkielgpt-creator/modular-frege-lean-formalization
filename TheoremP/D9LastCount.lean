module

public import TheoremP.D9ReadMarks

@[expose] public section

/-!
# One more ordinary stage than count positions

The decoder already gets the entire digit stream from the star tape.
Its length determines the last batch size once the first j counts are
known. Thus j entries suffice for j+1 ordinary stages, even when several
batches are empty. The lemma does not use a progress assumption.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

variable {α : Type} {j a : ℕ}

def sizeAt (bs : List (List α)) (i : ℕ) := (bs[i]?.getD []).length

lemma total_charged (j : ℕ) (bs : List (List α)) :
    ∑ i : Fin j, sizeAt bs i.val ≤ bs.flatten.length := by
  induction j generalizing bs with
  | zero => simp
  | succ j ih =>
    cases bs with
    | nil => simp [sizeAt]
    | cons d ds =>
      rw [Fin.sum_univ_succ,List.flatten_cons,List.length_append]
      exact Nat.add_le_add_left (ih ds) d.length

lemma last_charge (j : ℕ) (bs : List (List α)) (h : bs.length ≤ j + 1) :
    bs.flatten.length - (∑ i : Fin j, sizeAt bs i.val) = sizeAt bs j := by
  induction j generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [sizeAt]
    | cons d ds =>
      have hd : ds = [] := by simpa using h
      simp [hd,sizeAt]
  | succ j ih =>
    cases bs with
    | nil => simp [sizeAt]
    | cons d ds =>
      rw [Fin.sum_univ_succ,List.flatten_cons,List.length_append]
      change d.length + ds.flatten.length -
        (d.length + ∑ i : Fin j, sizeAt ds i.val) = sizeAt ds j
      rw [Nat.add_sub_add_left]
      exact ih ds (by simpa using h)

def pay (j : ℕ) (bs : List (List α)) (h : bs.flatten.length ≤ a) : MarkCounts j a :=
  ⟨fun i => sizeAt bs i.val, (total_charged j bs).trans h⟩

def splitSizes (u : Fin j → ℕ) (total stages : ℕ) : List ℕ :=
  List.ofFn fun i : Fin stages =>
    if h : i.val < j then u ⟨i.val,h⟩ else total - ∑ k, u k

theorem splitSizes_ok (bs : List (List α)) (h : bs.flatten.length ≤ a)
    (hs : bs.length ≤ j + 1) :
    splitSizes (pay j bs h).val bs.flatten.length bs.length = bs.map List.length := by
  unfold splitSizes
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hb : i < bs.length := by simpa using hi'
    rw [List.getElem_ofFn,List.getElem_map]
    have hget : sizeAt bs i = bs[i].length := by
      simp [sizeAt,List.getElem?_eq_getElem hb]
    by_cases hlt : i < j
    · simp only [dite_eq_left hlt,pay,hget]
    · have hij : i = j := by omega
      simp only [dite_eq_right hlt,pay]
      rw [last_charge j bs hs,← hij,hget]

end TheoremP.Mobius.Stage.Ordinary
