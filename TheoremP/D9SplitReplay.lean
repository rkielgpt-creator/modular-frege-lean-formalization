module

public import TheoremP.D9PendingCenters
public import TheoremP.D9SplitSlot
public import TheoremP.D9StarSegment
public import TheoremP.D9Half

@[expose] public section

/-!
# Concrete class data of the D9 cut snapshots and their mark-first readback

Private proof-complexity project, H10. The parameter z is zero for a
completed block and 50t for its possible final interruption. The stage
decoder can read marks without knowing the term. After identifying the
term, it supplies the original populations and recovers the entire center
set. This file handles one block, not the replay induction.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode

variable {m n b t a z : ℕ} {ι : Type}

section Query
variable (Jt : ι → Finset (E (m+b) m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι)
    (θ : ℝ) (t : ℕ) (ρ : Restriction (m+b) m (n+b) n)
    (st : State (n+b) n) (J : Term (n+b) n)

local notation "W" => classQueryMS Jt src θ t ρ st J
local notation "F" => freeBoardO ρ st
local notation "s₀" => src ρ J
local notation "h₀" => freeCnt Jt θ s₀ F
local notation "P₀" => popO Jt θ s₀

lemma selected_sum_query (B : ℕ) :
    ∑ i ∈ selFin Jt θ s₀ F t B, h₀ i ≤ ((W).toFinset.filter (FreeV st.P)).card := by
  have hinj : Set.InjOn (fun i : Fin B => (i : ℕ)) (selFin Jt θ s₀ F t B) :=
    fun i _ j _ h => Fin.ext h
  rw [← sum_image (f := fun i => h₀ i) hinj]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => freeCnt_eq Jt src θ ρ st J i)) ?_
  unfold classQueryMS
  refine classQuery_sum_le _ _ _ _ _ _ _ _ ?_
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hs := (mem_filter.mp hj).2
  rw [selected_iff, freeCnt_eq] at hs
  unfold TheoremP.D9Classes.Selected
  exact_mod_cast hs

lemma pop_of_query {v : Vtx (n+b) n} (hv : v ∈ W) {A : ℕ}
    (hh : ((W).toFinset.filter (FreeV st.P)).card ≤ 2 * A) :
    ρ.vertex v ∈ selectedPopulation (fun i : Fin (96 * A) => P₀ i)
      (selFin Jt θ s₀ F t (96 * A)) := by
  obtain ⟨_,i,hc,hs⟩ := TheoremP.D9Classes.mem_classQuery.mp hv
  have hsel : Selected t (P₀ i).card (h₀ i) i := by
    rw [selected_iff, freeCnt_eq]
    unfold TheoremP.D9Classes.Selected at hs
    exact_mod_cast hs
  have hcnt : h₀ i ≤ ((W).toFinset.filter (FreeV st.P)).card := by
    rw [freeCnt_eq]
    refine card_le_card ?_
    intro x hx
    obtain ⟨_,hf,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      (TheoremP.D9Classes.mem_classQuery.mpr ⟨hf, i, hx, hs⟩), hf⟩
  have hi := sel_index hsel
  have hlt : i < 96*A := by omega
  exact mem_biUnion.mpr ⟨⟨i,hlt⟩, mem_filter.mpr ⟨mem_univ _, hsel⟩,
    mem_filter.mpr ⟨mem_univ _, hc⟩⟩

lemma query_of_pop {v : Vtx (n+b) n} (hf : FreeV st.P v) {B : ℕ}
    (hv : ρ.vertex v ∈ selectedPopulation (fun i : Fin B => P₀ i)
      (selFin Jt θ s₀ F t B)) : v ∈ W := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hv
  have hs := (mem_filter.mp hi).2
  rw [selected_iff,freeCnt_eq] at hs
  refine TheoremP.D9Classes.mem_classQuery.mpr ⟨hf,i,(mem_filter.mp hp).2,?_⟩
  unfold TheoremP.D9Classes.Selected
  exact_mod_cast hs

end Query

/-- Center images do not assume agreement of the original vertex
order with the restricted order. -/
def centerImages (ρ : Restriction (m+b) m (n+b) n) (l : List (Step (n+b) n)) :=
  (centersAux l).toFinset.map ρ.vertex

theorem class_snapshot_fields (Jt : ι → Finset (E (m+b) m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι)
    (θ : ℝ) (t : ℕ) (ρ : Restriction (m+b) m (n+b) n)
    (st : State (n+b) n) (J : Term (n+b) n)
    (Eset : Finset (E (n+b) n)) (K : State (n+b) n → StList (n+b) n)
    (x : State (n+b) n)
    (hlen : (classQueryMS Jt src θ t ρ st J).length ≤ 100*t)
    (hx : x ∈ starBlockSt Eset false (classQueryMS Jt src θ t ρ st J) st K) :
    ∃ y l z, StarSegment (classQueryMS Jt src θ t ρ st J) st y l ∧
      (centerImages ρ l).card = l.length ∧
      let s := src ρ J
      let F := freeBoardO ρ st
      let B := 96 * (l.length + z)
      let sel := selFin Jt θ s F t B
      let picked := selectedPopulation (fun i : Fin B => popO Jt θ s i) sel
      (∑ i ∈ sel, freeCnt Jt θ s F i) ≤ 2 * (l.length + z) ∧ centerImages ρ l ⊆ picked ∧
      ((z = 0 ∧ x ∈ K y ∧ ∀ w ∈ F ∩ picked, ∃ e ∈ (y.P \ st.P).map ρ.edge, At w e) ∨
        (z = 50*t ∧ x = y)) := by
  obtain ⟨y,l,z,hs,hc,hh⟩ := starBlockSt_budget Eset K _ st x t hlen hx
  have hcard : (centerImages ρ l).card = l.length := by
    rw [centerImages, card_map, List.toFinset_card_of_nodup hs.distinct, hs.length]
  refine ⟨y,l,z,hs,hcard,?_⟩
  dsimp only
  refine ⟨(selected_sum_query Jt src θ t ρ st J _).trans hh, ?_, ?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    exact pop_of_query Jt src θ t ρ st J (hs.fresh v (List.mem_toFinset.mp hv)).1 hh
  · rcases hc with ⟨hz,hk,hcov⟩ | he
    · refine Or.inl ⟨hz,hk,?_⟩
      intro w hw
      obtain ⟨hf,hp⟩ := mem_inter.mp hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hf
      have hfree := (mem_filter.mp hv).2
      have hneg := hcov v (query_of_pop Jt src θ t ρ st J hfree hp)
      unfold FreeV at hneg
      push Not at hneg
      obtain ⟨e,he,hat⟩ := hneg
      refine ⟨ρ.edge e, mem_map.mpr ⟨e,mem_sdiff.mpr ⟨he,fun h => hfree e h hat⟩,rfl⟩,?_⟩
      rwa [ρ.incident]
    · exact Or.inr he

/-- The word supplied by this block identifies its marks before the
populations are used. On supplying them it recovers all current centers.
The selection and coverage hypotheses come from class_snapshot_fields. -/
theorem splitReadback (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (s : ι)
    (F current pending : Finset (Vtx (m+b) m)) (T now : Finset (E (m+b) m))
    (a t z : ℕ) (ht : 0 < t) (M : Finset (Fin a)) (marks : M → MarkDigit t)
    (bits : Fin a → Fin 4) (hT : IsMatching T) (hnow : now ⊆ T)
    (hlater : ∀ x ∈ pending \ current, x ∈ F ∧ ∃ e ∈ T \ now, At x e)
    (hsize : (current \ pending).card = a - M.card)
    (hhalf : ∑ i ∈ selFin Jt θ s F t (96 * (a+z)), freeCnt Jt θ s F i ≤ 2 * (a+z))
    (hcur : current ⊆ selectedPopulation (fun i : Fin (96*(a+z)) => popO Jt θ s i)
        (selFin Jt θ s F t (96 * (a+z))))
    (hcomplete : (∀ w ∈ F ∩ selectedPopulation (fun i : Fin (96*(a+z)) => popO Jt θ s i)
        (selFin Jt θ s F t (96 * (a+z))), ∃ e ∈ now, At w e) ∨ pending ⊆ current) :
    let Pop := fun i : Fin (96*(a+z)) => popO Jt θ s i
    ∃ word : (Fin a → RegSlot t) × (Fin z → PackDigit),
      (∀ i, earlyMark t (word.1 i) = if hi : i ∈ M then some (marks ⟨i,hi⟩) else none) ∧
      (splitDecode Pop a t z le_rfl word).map
        (fun d => (readCenters Pop pending d.2.1.1, d.2.2.2)) = some (current,bits) := by
  let Pop := fun i : Fin (96*(a+z)) => popO Jt θ s i
  have hc := centerField_mem Jt θ s F t (a+z) (96*(a+z)) (current \ pending)
    (fun w hw => mem_biUnion.mp (hcur (mem_sdiff.mp hw).1))
    (sel_total Jt θ s F t (a+z) _ ht hhalf)
  rw [hsize] at hc
  let d : SplitData Pop a t z :=
    ⟨M, ⟨centerField Jt θ s F t (96*(a+z)) (current \ pending), hc⟩,marks,bits⟩
  refine ⟨splitEncode Pop a t z le_rfl d, split_read_mark Pop a t z le_rfl d, ?_⟩
  rw [splitDecode_encode, Option.map_some]
  exact congrArg (fun w => some (w,bits))
    (readCenters_correct Pop _ hT hnow hcur hlater hcomplete)

end TheoremP.Mobius.Stage
