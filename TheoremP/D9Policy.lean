module

public import TheoremP.D9Classes

@[expose] public section

/-!
# The class query and the saturation query as policies (for the stage tree's parameters)

The stage tree of the companion-reader seat (`D9Stage.lean`, `Mobius.Stage.tree`) takes two
parameters, `query : State → Term → List Vtx` and `sat : State → List Vtx`.  This file defines
them generically, over any vertex type `V`, state type `S` and term type `T`, so that they
instantiate those parameters with `V = Vtx m n`, `S = State m n`, `T = Term m n` and
`free st w = FreeV st.P w`, without importing a file that is not on main.

* `freeCount free cls st J i`: `h_i`, the number of free vertices of class `i` of the term.
* `Selected`: both selection tests of MixedSwitching §Class selection.
* `classQuery`: the free vertices in selected classes, as a list.
* `satQuery`: the vertices passing a given saturation test, as a list (the tree's star block
  skips those no longer free, so "the first free vertex passing the test, repeatedly" is the
  star block run on this list).
* `mem_classQuery`, `mem_satQuery`: membership.
* `not_selected`: a class that is not selected fails one test, in the form `nonselected_le`
  takes.
* `nonselected_policy_le`: hence the free vertices outside the query, weighted by the free
  degree bound `8 · 2^{-i} n`, contribute at most `c n / 2`.

The class map `cls`, the original populations `pop` and the saturation test are parameters:
they are data of the original board, which the restricted state does not carry.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.D9Classes
open Finset Classical

variable {V S T : Type} [Fintype V]

/-- `h_i`: free vertices of class `i` of the term `J` in the state `st`. -/
def freeCount (free : S → V → Prop) (cls : T → V → Option ℕ) (st : S) (J : T) (i : ℕ) : ℕ :=
  (univ.filter fun w => free st w ∧ cls J w = some i).card

/-- Both selection tests. -/
def Selected (free : S → V → Prop) (cls : T → V → Option ℕ) (pop : T → ℕ → ℝ) (c C t : ℝ)
    (st : S) (J : T) (i : ℕ) : Prop :=
  c * pop J i / (C*t) < freeCount free cls st J i ∧
  c / (C*((i:ℝ)+1)^2) < freeCount free cls st J i * (1/2:ℝ)^i

/-- **The simultaneous class query.** -/
def classQuery (free : S → V → Prop) (cls : T → V → Option ℕ) (pop : T → ℕ → ℝ) (c C t : ℝ)
    (st : S) (J : T) : List V :=
  (univ.filter fun w => free st w ∧ ∃ i, cls J w = some i ∧
    Selected free cls pop c C t st J i).toList

/-- **The saturation query.** -/
def satQuery (saturated : S → V → Prop) (st : S) : List V :=
  (univ.filter fun w => saturated st w).toList

lemma mem_classQuery {free : S → V → Prop} {cls : T → V → Option ℕ} {pop : T → ℕ → ℝ}
    {c C t : ℝ} {st : S} {J : T} {w : V} :
    w ∈ classQuery free cls pop c C t st J ↔
      free st w ∧ ∃ i, cls J w = some i ∧ Selected free cls pop c C t st J i := by
  unfold classQuery
  rw [mem_toList, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma mem_satQuery {saturated : S → V → Prop} {st : S} {w : V} :
    w ∈ satQuery saturated st ↔ saturated st w := by
  unfold satQuery
  rw [mem_toList, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma classQuery_nodup (free : S → V → Prop) (cls : T → V → Option ℕ) (pop : T → ℕ → ℝ)
    (c C t : ℝ) (st : S) (J : T) : (classQuery free cls pop c C t st J).Nodup :=
  nodup_toList _

/-- A class that is not selected fails one of the two tests. -/
lemma not_selected {free : S → V → Prop} {cls : T → V → Option ℕ} {pop : T → ℕ → ℝ}
    {c C t : ℝ} {st : S} {J : T} {i : ℕ} (h : ¬ Selected free cls pop c C t st J i) :
    (freeCount free cls st J i : ℝ) ≤ c * pop J i / (C*t) ∨
    (freeCount free cls st J i : ℝ) * (1/2:ℝ)^i ≤ c / (C*((i:ℝ)+1)^2) := by
  unfold Selected at h
  by_cases h1 : c * pop J i / (C*t) < freeCount free cls st J i
  · exact Or.inr (not_lt.mp fun h2 => h ⟨h1, h2⟩)
  · exact Or.inl (not_lt.mp h1)

/-- **After the class query the non-selected classes contribute at most `c n / 2`.** -/
theorem nonselected_policy_le (free : S → V → Prop) (cls : T → V → Option ℕ)
    (pop : T → ℕ → ℝ) {c C t n : ℝ} (st : S) (J : T) (I : Finset ℕ)
    (hpop : ∀ i ∈ I, 0 ≤ pop J i) (hc : 0 ≤ c) (hC : 2^24 ≤ C) (ht : 0 < t) (hn : 0 ≤ n)
    (hsum : ∑ i ∈ I, (1/2:ℝ)^i * pop J i ≤ 16384 * t) :
    ∑ i ∈ I.filter (fun i => ¬ Selected free cls pop c C t st J i),
      (freeCount free cls st J i : ℝ) * (8 * (1/2:ℝ)^i * n) ≤ c * n / 2 := by
  refine nonselected_le _ (fun i => (freeCount free cls st J i : ℝ)) (pop J)
    (fun i hi => hpop i (mem_filter.mp hi).1) hc hC ht hn
    (fun i hi => not_selected (mem_filter.mp hi).2) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => ?_) hsum
  exact mul_nonneg (by positivity) (hpop i hi)

end TheoremP.D9Classes
