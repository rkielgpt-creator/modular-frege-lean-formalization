module

public import TheoremP.D9TagZero
public import TheoremP.D9StepsFict
public import TheoremP.D9Centers

@[expose] public section

/-!
# A concrete tree side from the witness log; (F1) and (Z1)–(Z3) discharged (port item 2)

For a pair `(ρ, T)` with witness log `log` (most recent first, as in `s₀`), the star answers of
the path, in chronological order, are `logStars log.reverse`; their centers are
`centersAux log.reverse`.  The tree side `TreeSide.ofLog`:

* `order ρ T` = the star answers, then the other edges of `T`;
* `tag ρ T e` = tag 0 for a star answer, `tagRest ρ T e` (never tag 0) otherwise;
* `fictSet` = the `CState` transcripts of `s₀ family log used₀` of full length.

With `centers ρ T = centersAux log.reverse`:

* (Z1) `z1_ofLog`: `|centers| = #tag 0` (`logStars_length`: one star answer per center);
* (Z2) `z2_ofLog`: `slots = #tag 0` (`slots_length`);
* (Z3) `z3_ofLog`: each center and its choice are on opposite sides (`cstate_fresh`, `slots_opp`);
* (F1) `f1_ofLog`: the order is nodup and lists only edges of `T`, from the tree fact
  **`TreeStars`**: the star answers of the witness path are pairwise distinct and lie in `T`
  (exact statement below; for the third seat).

`hlayer_ofLog`: `hlayer` (ii) and (iii) for this tree side, from `TreeStars`, `IsMatching T`,
and (F2), (F3) (third seat, `cstate_fresh`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage Switch.DNF

variable {m n b : ℕ}

/-- The star answers of a step list, in order. -/
def logStars {a c : ℕ} : List (Step a c) → List (E a c)
  | [] => []
  | .star _ e :: l => e :: logStars l
  | _ :: l => logStars l

lemma logStars_length {a c : ℕ} : ∀ l : List (Step a c), (logStars l).length = (centersAux l).length
  | [] => rfl
  | s :: l => by cases s <;> simp [logStars, centersAux, logStars_length l]

/-- **The tree fact for the third seat**: the star answers of the witness path are pairwise
distinct and are edges of `T`. -/
def TreeStars {a c : ℕ} (log : List (Step a c)) (T : Finset (E a c)) : Prop :=
  (logStars log.reverse).Nodup ∧ ∀ e ∈ logStars log.reverse, e ∈ T

/-- The order: the star answers, then the rest of `T`. -/
def orderOf {a c : ℕ} (log : List (Step a c)) (T : Finset (E a c)) : List (E a c) :=
  logStars log.reverse ++ (T.filter fun e => e ∉ logStars log.reverse).toList

/-- The tags: `0` on the star answers (with seed bit `bit e`), `tagRest` elsewhere. -/
def tagOf {a c : ℕ} (log : List (Step a c)) (bit : E a c → Bool)
    (tagRest : E a c → Fin 4 × Bool) (e : E a c) : Fin 4 × Bool :=
  if e ∈ logStars log.reverse then (0, bit e) else tagRest e

/-- **The tree side read off the witness logs.** -/
def TreeSide.ofLog {γ : Type} (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool) :
    TreeSide γ (n+b) n (Vtx (n+b) n) :=
  TreeSide.ofCState (fun ρ T => orderOf (wlog ρ T) T)
    (fun ρ T => tagOf (wlog ρ T) (bit ρ T) (tagRest ρ T))
    (fun ρ T => s₀ (fam ρ T) (wlog ρ T) (used ρ T))
    (fun ρ T => (s₀ (fam ρ T) (wlog ρ T) (used ρ T)).slots.length)

section
variable {γ : Type} (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

/-- The tag-0 edges are exactly the star answers. -/
lemma withTag_zero_ofLog (y : Input γ (n+b) n (Vtx (n+b) n))
    (hrest : ∀ e, (tagRest y.1.1 y.1.2 e).1 ≠ 0) :
    withTag (TreeSide.ofLog fam wlog used bit tagRest) y 0 = logStars (wlog y.1.1 y.1.2).reverse := by
  simp only [withTag, TreeSide.ofLog, TreeSide.ofCState, orderOf, List.filter_append]
  rw [List.filter_eq_self.mpr ?_, List.filter_eq_nil_iff.mpr ?_, List.append_nil]
  · intro e he
    rw [mem_toList, mem_filter] at he
    simp [tagOf, he.2, hrest]
  · intro e he
    simp [tagOf, he]

/-- (Z1): one center per tag-0 edge. -/
theorem z1_ofLog (y : Input γ (n+b) n (Vtx (n+b) n))
    (hrest : ∀ e, (tagRest y.1.1 y.1.2 e).1 ≠ 0) :
    (centersAux (wlog y.1.1 y.1.2).reverse).length =
      (withTag (TreeSide.ofLog fam wlog used bit tagRest) y 0).length := by
  rw [withTag_zero_ofLog fam wlog used bit tagRest y hrest, logStars_length]

/-- (Z2): one slot per tag-0 edge. -/
theorem z2_ofLog (y : Input γ (n+b) n (Vtx (n+b) n))
    (hrest : ∀ e, (tagRest y.1.1 y.1.2 e).1 ≠ 0) :
    (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length =
      (withTag (TreeSide.ofLog fam wlog used bit tagRest) y 0).length := by
  rw [← z1_ofLog fam wlog used bit tagRest y hrest]
  exact slots_length _ _ _ _

/-- The choices are a full-length transcript of `s₀`. -/
lemma fictSet_ofLog (y : Input γ (n+b) n (Vtx (n+b) n)) :
    (TreeSide.ofLog fam wlog used bit tagRest).fictSet y.1.1 y.1.2 =
      transcripts CState.opts CState.next
        (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length
        (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)) := rfl

/-- (Z3): each center and its choice lie on opposite sides. -/
theorem z3_ofLog (y : Input γ (n+b) n (Vtx (n+b) n))
    (hy : y.2 ∈ (TreeSide.ofLog fam wlog used bit tagRest).fictSet y.1.1 y.1.2) :
    ∀ p ∈ (centersAux (wlog y.1.1 y.1.2).reverse).zip y.2, (pairEdge p.1 p.2).isSome := by
  rw [fictSet_ofLog] at hy
  set s := s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)
  obtain ⟨-, -, hF⟩ := cstate_fresh _ s y.2 hy
  have hL := List.forall₂_iff_get.1 hF
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, lt_min_iff] at hi
  have hsl : s.slots.length = (centersAux (wlog y.1.1 y.1.2).reverse).length :=
    slots_length _ _ _ _
  have hi1 : i < (centersAux (wlog y.1.1 y.1.2).reverse).length := by omega
  have hi2 : i < y.2.length := by omega
  have hmem := (hL.2 i (by simp only [List.length_take]; omega) hi2).1
  have hopp := s₀_opp (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2) s.slots.length i
    (by show i < (s.slots.take s.slots.length).length; rw [List.length_take]; omega) hi1
  obtain ⟨e, he⟩ := pairEdge_of_opp (hopp (by simpa using hmem))
  simp only [List.getElem_zip]
  rw [he]; rfl

/-- (F1) from `TreeStars`. -/
theorem f1_ofLog (y : Input γ (n+b) n (Vtx (n+b) n))
    (hst : TreeStars (wlog y.1.1 y.1.2) y.1.2) :
    ((TreeSide.ofLog fam wlog used bit tagRest).order y.1.1 y.1.2).Nodup ∧
      ∀ e ∈ (TreeSide.ofLog fam wlog used bit tagRest).order y.1.1 y.1.2, e ∈ y.1.2 := by
  simp only [TreeSide.ofLog, TreeSide.ofCState, orderOf]
  refine ⟨List.nodup_append.mpr ⟨hst.1, nodup_toList _, ?_⟩, fun e he => ?_⟩
  · intro e he f hf
    rw [mem_toList, mem_filter] at hf
    rintro rfl; exact hf.2 he
  · rcases List.mem_append.mp he with h | h
    · exact hst.2 e h
    · rw [mem_toList, mem_filter] at h; exact h.1

end

/-- **`hlayer` (ii) and (iii) for the tree side read off the witness logs**: from `TreeStars`,
`IsMatching T`, tags off the star answers never `0`, and (F2), (F3) (third seat). -/
theorem hlayer_ofLog {j N₂ L : ℕ}
    (fam : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (Wp : WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hy : y.2 ∈ (TreeSide.ofLog fam wlog used bit tagRest).fictSet y.1.1 y.1.2)
    (hj : ((TreeSide.ofLog fam wlog used bit tagRest).order y.1.1 y.1.2).length = j)
    (hrest : ∀ e, (tagRest y.1.1 y.1.2 e).1 ≠ 0)
    (hT : IsMatching y.1.2) (hst : TreeStars (wlog y.1.1 y.1.2) y.1.2)
    (hnd : (centersAux (wlog y.1.1 y.1.2).reverse ++ y.2).Nodup)
    (hcross : ∀ e ∈ newCommits (TreeSide.ofLog fam wlog used bit tagRest) y,
      Sum.inl e.1 ∉ centersAux (wlog y.1.1 y.1.2).reverse ++ y.2 ∧
      Sum.inr e.2 ∉ centersAux (wlog y.1.1 y.1.2).reverse ++ y.2) :
    let S := TreeSide.ofLog fam wlog used bit tagRest
    let Dt := EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) (mkWord S Wp)
    (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length =
        wordA (enc Dt S y).2 ∧
      (enc Dt S y).1 ∈ layer (m+b) m (m - n + wordα (enc Dt S y).2) := by
  intro S Dt
  have f1 := f1_ofLog fam wlog used bit tagRest y hst
  have hy' : y.2 ∈ transcripts CState.opts CState.next
      (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)).slots.length
      (s₀ (fam y.1.1 y.1.2) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2)) := hy
  exact hlayer_tree CState.opts CState.next _ (fun ρ T => centersAux (wlog ρ T).reverse) S Wp y _
    hj hy' hT f1.1 f1.2 hnd hcross (z1_ofLog fam wlog used bit tagRest y hrest)
    (z2_ofLog fam wlog used bit tagRest y hrest) (z3_ofLog fam wlog used bit tagRest y hy)

end TheoremP.Mobius.Deferred
