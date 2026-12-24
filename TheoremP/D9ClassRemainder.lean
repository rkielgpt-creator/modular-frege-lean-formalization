module

public import TheoremP.D9DelayedTree
public import TheoremP.D9Policy

@[expose] public section

/-!
# The class policy leaves few unqueried edges

The hypotheses isolate the sampling facts. For each term, the low graph
contains the edges whose two endpoints are unclassified. A class-i vertex
has restricted degree at most 8·2^(-i)·n. Together with the original population
bound, these give the needed free-edge estimate at every class block.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.D9Classes

variable {m n : ℕ}

/-- Sampling and class populations imply the exact local bound used by
`delayedCap_supWit`. The cap does not apply to the entire unqueried term. -/
theorem classRemainder_of_sampling (fam : List (Term m n))
    (cls : Term m n → Vtx m n → Option ℕ) (pop : Term m n → ℕ → ℝ)
    (I : Term m n → Finset ℕ) {C t : ℝ} (hC : 2^24 ≤ C) (ht : 0 < t)
    (hidx : ∀ J ∈ fam, ∀ w i, cls J w = some i → i ∈ I J)
    (hpop : ∀ J ∈ fam, ∀ i ∈ I J, 0 ≤ pop J i)
    (hsum : ∀ J ∈ fam, ∑ i ∈ I J, (1/2:ℝ)^i * pop J i ≤ 16384 * t)
    (hdeg : ∀ J ∈ fam, ∀ w i, cls J w = some i →
      ((J.C.filter (At w)).card : ℝ) ≤ 8 * (1/2:ℝ)^i * n)
    (hlow : ∀ J ∈ fam,
      ((J.C.filter fun e => cls J (.inl e.1) = none ∧ cls J (.inr e.2) = none).card : ℝ)
        ≤ (n:ℝ) / 2^14) :
    ClassRemainder fam (n/4096)
      (classQuery (fun st w => FreeV st.P w) cls pop (1/4096) C t) := by
  intro st J hJ
  let free := fun (s : State m n) w => FreeV s.P w
  let Q := classQuery free cls pop (1/4096) C t st J
  let R := J.C.filter fun e => freeE st.P e ∧ Sum.inl e.1 ∉ Q ∧ Sum.inr e.2 ∉ Q
  let L := J.C.filter fun e => cls J (.inl e.1) = none ∧ cls J (.inr e.2) = none
  let S := (I J).filter fun i => ¬ Selected free cls pop (1/4096) C t st J i
  let F := fun i => univ.filter fun w => free st w ∧ cls J w = some i
  let W := fun i => (F i).biUnion fun w => J.C.filter (At w)
  have hsub : R ⊆ L ∪ S.biUnion W := by
    intro e he
    obtain ⟨he,hf,hrow,hcol⟩ := mem_filter.mp he
    have hit : ∀ w i, free st w → w ∉ Q → At w e → cls J w = some i →
        e ∈ S.biUnion W := by
      intro w i hw hn ha hi
      have ns : ¬Selected free cls pop (1/4096) C t st J i :=
        fun hs => hn (mem_classQuery.mpr ⟨hw, i, hi, hs⟩)
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hidx J hJ w i hi, ns⟩,
        mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw, hi⟩, mem_filter.mpr ⟨he, ha⟩⟩⟩
    cases hr : cls J (.inl e.1) with
    | some i => exact mem_union_right _ (hit _ i hf.1 hrow rfl hr)
    | none =>
      cases hc : cls J (.inr e.2) with
      | some i => exact mem_union_right _ (hit _ i hf.2 hcol rfl hc)
      | none => exact mem_union_left _ (mem_filter.mpr ⟨he,hr,hc⟩)
  have hW (i : ℕ) : ((W i).card : ℝ) ≤
      (freeCount free cls st J i : ℝ) * (8 * (1/2:ℝ)^i * n) := by
    have h1 : (W i).card ≤ ∑ w ∈ F i, (J.C.filter (At w)).card := card_biUnion_le
    have h2 := Nat.cast_le (α := ℝ) |>.mpr h1
    rw [Nat.cast_sum] at h2
    refine h2.trans ?_
    have h3 := sum_le_sum (s := F i) (fun w hw => hdeg J hJ w i (mem_filter.mp hw).2.2)
    rw [sum_const, nsmul_eq_mul] at h3
    exact h3
  have hbound := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show (S.biUnion W).card ≤ ∑ i ∈ S, (W i).card from card_biUnion_le) _))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hbound
  rw [Nat.cast_add, Nat.cast_sum] at hr
  have hs := (sum_le_sum (s := S) (fun i _ => hW i)).trans
    (nonselected_policy_le free cls pop st J (I J) (hpop J hJ)
      (by norm_num : (0:ℝ) ≤ 1/4096) hC ht (Nat.cast_nonneg n) (hsum J hJ))
  have hl : (L.card : ℝ) ≤ (n:ℝ) / 2^14 := hlow J hJ
  have res : (R.card : ℝ) * 4096 ≤ n := by linarith
  change R.card ≤ n / 4096
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4096)).mpr (by exact_mod_cast res)

end TheoremP.Mobius.Stage
