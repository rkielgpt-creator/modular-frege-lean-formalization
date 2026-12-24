module

public import TheoremP.D9SupportFam

@[expose] public section

/-!
# Completed and interrupted class blocks in the actual D9 cut snapshots

Private proof-complexity project, H10. The starBlockSt model stops on the
first admissible answer already in B. This file keeps the interrupted
case separate. A completed block covers every queried vertex. An
interruption can occur only at the end of the snapshot log.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n : ℕ}

structure StarSegment (ws : List (Vtx m n)) (st y : State m n) (l : List (Step m n)) : Prop where
  log : y.log = l ++ st.log
  steps : ∀ s ∈ l, ∃ w ∈ ws, ∃ e, At w e ∧ s = .star w e
  mono : st.P ⊆ y.P
  count : y.P.card = st.P.card + l.length
  fresh : ∀ w ∈ centersAux l, w ∈ ws ∧ FreeV st.P w
  distinct : (centersAux l).Nodup
  length : (centersAux l).length = l.length

lemma StarSegment.empty (ws : List (Vtx m n)) (st : State m n) :
    StarSegment ws st st [] := by
  exact ⟨rfl, by simp, subset_rfl, by simp, by simp [centersAux], by simp [centersAux], rfl⟩

lemma StarSegment.skip {ws : List (Vtx m n)} {st y : State m n} {l : List (Step m n)}
    (h : StarSegment ws st y l) (w : Vtx m n) : StarSegment (w :: ws) st y l := by
  refine ⟨h.log, ?_, h.mono, h.count, ?_, h.distinct, h.length⟩
  · intro s hs
    obtain ⟨v,hv,he⟩ := h.steps s hs
    exact ⟨v,List.mem_cons_of_mem _ hv,he⟩
  · intro v hv
    exact ⟨List.mem_cons_of_mem _ (h.fresh v hv).1, (h.fresh v hv).2⟩

def starPush (st : State m n) (w : Vtx m n) (e : E m n) : State m n :=
  { st with P := insert e st.P, log := .star w e :: st.log }

lemma StarSegment.push {ws : List (Vtx m n)} {st y : State m n} {l : List (Step m n)}
    {w : Vtx m n} {e : E m n} (h : StarSegment ws (starPush st w e) y l)
    (hf : FreeV st.P w) (hat : At w e) :
    StarSegment (w :: ws) st y (l ++ [.star w e]) := by
  have hn : w ∉ centersAux l := fun hw =>
    (h.fresh w hw).2 e (mem_insert_self e st.P) hat
  have he : e ∉ st.P := fun he' => hf e he' hat
  refine ⟨?_, ?_, Subset.trans (subset_insert _ _) h.mono, ?_, ?_, ?_, ?_⟩
  · rw [h.log, List.append_assoc]; rfl
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨v,hv,hv'⟩ := h.steps s hs
      exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩
    · exact ⟨w,List.mem_cons_self,e,hat,List.mem_singleton.mp hs⟩
  · rw [h.count]
    simp only [starPush, card_insert_of_notMem he, List.length_append, List.length_singleton]
    omega
  · intro v hv
    rw [centersAux_append] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ⟨List.mem_cons_of_mem _ (h.fresh v hv).1,
        fun f hf' => (h.fresh v hv).2 f (mem_insert_of_mem hf')⟩
    · have : v = w := by simpa [centersAux] using hv
      subst v
      exact ⟨List.mem_cons_self,hf⟩
  · rw [centersAux_append]
    rw [← List.nodup_reverse]
    simpa [centersAux,hn] using h.distinct
  · simp [centersAux_append, centersAux, h.length]

/-- Every actual snapshot passes through a block with one answer per
logged center. Either all queries have been covered and control has
passed to K, or the log ends at this block. -/
theorem starBlockSt_segment (Eset : Finset (E m n))
    (K : State m n → StList m n) :
    ∀ (ws : List (Vtx m n)) (st x : State m n), x ∈ starBlockSt Eset false ws st K →
      ∃ y l, StarSegment ws st y l ∧
        ((x ∈ K y ∧ ∀ w ∈ ws, ¬ FreeV y.P w) ∨ x = y)
  | [], st, x, hx => ⟨st, [], .empty [] st, Or.inl ⟨hx,by simp⟩⟩
  | w :: ws, st, x, hx => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw] at hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hx
          exact ⟨starPush st w e, [.star w e],
            (StarSegment.empty ws (starPush st w e)).push hw h1.1, Or.inr hx⟩
        · simp only [ite_eq_left h1, ite_eq_right h2] at hx
          obtain ⟨y,l,hs,hr⟩ := starBlockSt_segment Eset K ws (starPush st w e) x hx
          refine ⟨y,_,hs.push hw h1.1, ?_⟩
          rcases hr with ⟨hk, hc⟩ | h
          · refine Or.inl ⟨hk, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact fun h => h e (hs.mono (mem_insert_self _ _)) h1.1
            · exact hc _ hv
          · exact Or.inr h
      · simp [ite_eq_right h1] at hx
    · simp only [starBlockSt, ite_eq_right hw] at hx
      obtain ⟨y,l,hs,hr⟩ := starBlockSt_segment Eset K ws st x hx
      refine ⟨y,l,hs.skip w, ?_⟩
      rcases hr with ⟨hk,hc⟩ | h
      · refine Or.inl ⟨hk, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact fun h => hw fun e he => h e (hs.mono he)
        · exact hc _ hv
      · exact Or.inr h

/-- If the block was completed, the initially free queries can be
charged to the two endpoints of each recorded answer. -/
theorem StarSegment.half {ws : List (Vtx m n)} {st y : State m n} {l : List (Step m n)}
    (h : StarSegment ws st y l) (hc : ∀ w ∈ ws, ¬ FreeV y.P w) :
    (ws.toFinset.filter (FreeV st.P)).card ≤ 2 * l.length := by
  have hh : ws.toFinset.filter (FreeV st.P) ⊆ ends (y.P \ st.P) := by
    intro v hv
    obtain ⟨hm, hf⟩ := mem_filter.mp hv
    have hneg := hc v (List.mem_toFinset.mp hm)
    unfold FreeV at hneg
    push Not at hneg
    obtain ⟨e, he, hat⟩ := hneg
    have hed := mem_sdiff.mpr ⟨he,fun h' => hf e h' hat⟩
    cases v with
    | inl r => exact mem_union_left _ (mem_image.mpr ⟨e,hed,congrArg Sum.inl hat⟩)
    | inr c => exact mem_union_right _ (mem_image.mpr ⟨e,hed,congrArg Sum.inr hat⟩)
  have hcard : (y.P \ st.P).card = l.length := by
    rw [card_sdiff_of_subset h.mono,h.count]; omega
  exact (card_le_card hh).trans ((ends_card _).trans (by rw [hcard]))


/-- Every cut snapshot has the completed-block budget or one terminal
allowance, using only the class-query length bound in the second case. -/
theorem starBlockSt_budget (Eset : Finset (E m n)) (K : State m n → StList m n)
    (ws : List (Vtx m n)) (st x : State m n) (t : ℕ) (hlen : ws.length ≤ 100 * t)
    (hx : x ∈ starBlockSt Eset false ws st K) :
    ∃ y l z, StarSegment ws st y l ∧
      ((z = 0 ∧ x ∈ K y ∧ ∀ w ∈ ws, ¬ FreeV y.P w) ∨ (z = 50 * t ∧ x = y)) ∧
      (ws.toFinset.filter (FreeV st.P)).card ≤ 2 * (l.length + z) := by
  obtain ⟨y,l,hs,hr⟩ := starBlockSt_segment Eset K ws st x hx
  rcases hr with ⟨hk,hc⟩ | he
  · exact ⟨y,l,0,hs,Or.inl ⟨rfl,hk,hc⟩,by simpa using hs.half hc⟩
  · refine ⟨y,l,50*t,hs,Or.inr ⟨rfl,he⟩,?_⟩
    have h0 := (card_filter_le ws.toFinset (FreeV st.P)).trans
      ((List.toFinset_card_le ws).trans hlen)
    omega

end TheoremP.Mobius.Stage
