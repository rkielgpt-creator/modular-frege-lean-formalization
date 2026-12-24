module

public import TheoremP.D9LastCount

@[expose] public section

/-!
# Reading the correction stream one prefix at a time

At an intermediate stage the decoder knows only the views requested
so far. Use the same total length and the same word throughout. No
future view or total number of stages is an input to this reader.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

variable {M N Q j : ℕ} {α : Type}

theorem Run.cut {xs : List (Term M N)} {view : α → View M N}
    {src : α → Option (Term M N)} {live : α → Finset (E M N)}
    {center : E M N → Vtx M N} {B A R : Finset (E M N)}
    {ps : List α} {bs : List (List (Fin Q × Bool))}
    (h : Run xs view src live center B ps A bs R) (k : ℕ) :
    ∃ C, Run xs view src live center B (ps.take k) A (bs.take k) C ∧
         Run xs view src live center B (ps.drop k) C (bs.drop k) R := by
  induction k generalizing ps A bs with
  | zero =>
    have ha := Subset.trans h.cost.2.1 h.cost.1
    exact ⟨A,.nil ha,h⟩
  | succ k ih =>
    cases h with
    | nil h => exact ⟨_,.nil h,.nil h⟩
    | cons hr hs hsub hwin hc tail =>
      obtain ⟨C,hp,hq⟩ := ih tail
      exact ⟨C,.cons hr hs hsub hwin hc hp,hq⟩

theorem splitSizes_take (u : Fin j → ℕ) (total n k : ℕ) :
    splitSizes u total (min k n) = (splitSizes u total n).take k := by
  apply List.ext_getElem
  · simp [splitSizes]
  · intro i hi hi'
    rw [List.getElem_take]
    simp only [splitSizes,List.getElem_ofFn]

theorem take_batches (bs : List (List α)) (n : ℕ) :
    bs.flatten.take (((bs.take n).map List.length).sum) = (bs.take n).flatten := by
  have he : ((bs.take n).map List.length).sum = (bs.take n).flatten.length := by
    generalize bs.take n = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]
  rw [he]
  conv_lhs =>
    arg 2
    rw [← List.take_append_drop n bs,List.flatten_append]
  rw [List.take_left]

def readPrefix {t N₂ L : ℕ} (ht : 0 < t) (hj : 2^20*t ≤ j)
    (xs : List (Term M N)) (vs : List (View M N)) (w : SplitWord j N₂ L t) :
    Option (Finset (E M N) × List (Option (Term M N)) × Finset (Vtx M N)) := do
  let u ← countsFrom ht hj w
  let digits := readDigits ht (Scheduled.restore ht hj w)
  let ns := splitSizes u digits.length vs.length
  readMarks xs vs ns (digits.take ns.sum) ∅

theorem Run.read_prefix {t N₂ L : ℕ} {ht : 0 < t} {hj : 2^20*t ≤ j}
    {xs : List (Term M N)} {view : α → View M N}
    {src : α → Option (Term M N)} {live : α → Finset (E M N)}
    {center : E M N → Vtx M N} {B R : Finset (E M N)}
    {ps : List α} {bs : List (List (MarkDigit t))}
    (h : Run xs view src live center B ps ∅ bs R)
    (hs : bs.length ≤ j + 1) (w : SplitWord j N₂ L t)
    (hu : countsFrom ht hj w = some (fun i : Fin j => sizeAt bs i.val))
    (hd : readDigits ht (Scheduled.restore ht hj w) = bs.flatten) (n : ℕ) :
    ∃ C, Run xs view src live center B (ps.take n) ∅ (bs.take n) C ∧
      Run xs view src live center B (ps.drop n) C (bs.drop n) R ∧
      readPrefix ht hj xs ((ps.map view).take n) w =
        some (C,(ps.map src).take n,C.image center) := by
  obtain ⟨C,hp,hq⟩ := h.cut n
  refine ⟨C,hp,hq,?_⟩
  have he : splitSizes (fun i : Fin j => sizeAt bs i.val) bs.flatten.length bs.length =
      bs.map List.length := splitSizes_ok bs (le_refl _) hs
  have hl := h.cost.2.2.1
  unfold readPrefix
  rw [hu]
  simp only [Option.bind_eq_bind,Option.bind_some,hd,List.length_take,List.length_map]
  rw [← hl,splitSizes_take,he]
  simp only [← List.map_take]
  rw [take_batches]
  have hr := hp.read
  rw [sdiff_empty] at hr
  exact hr

end TheoremP.Mobius.Stage.Ordinary
