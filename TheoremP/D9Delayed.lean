module

public import TheoremP.D9Potential

@[expose] public section

/-!
# Charging diffuse exclusions only at later saturations

The stage marker precedes the class queries. A cap for the free edges after those
queries need not hold when the marker enters the log. In place of a bound on
each whole term, this file asks for a cap only at a later saturation and only
on edges that remain free. There is no cap to check for an unfinished last stage.

The invariant is uniform in a set of edges retained for accounting. At a
saturation one may reset this set to the entire free board before the answer.
At a stage one uses the very same retained set on the shorter prefix.

HELD H10. Proof research. This file handles the accounting implication.
The query policy still has to supply the free-edge bound.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {a c : ℕ}

/-- Each marked term has at most A free edges by the time of any later
saturation answer. No condition is imposed at the marker itself. -/
def DelayedCap (fam : List (Term a c)) (A : ℕ) (log : List (Step a c)) : Prop :=
  ∀ pre w e suf, pre ++ .sat w e :: suf = log →
    ∀ j, Step.stage j ∈ pre →
      ((stepX fam (.stage j)).filter (freeE (prefP pre))).card ≤ A

/-- It is enough to find one intermediate prefix with the desired bound.
In particular this prefix can be the end of the class block for that stage. -/
theorem delayedCap_of_intermediate (fam : List (Term a c)) (A : ℕ) (log : List (Step a c))
    (h : ∀ pre w e suf, pre ++ .sat w e :: suf = log →
      ∀ j, Step.stage j ∈ pre → ∃ P : Finset (E a c), P ⊆ prefP pre ∧
        ((stepX fam (.stage j)).filter (freeE P)).card ≤ A) :
    DelayedCap fam A log := by
  intro pre w e suf he j hj
  obtain ⟨P, hP, hA⟩ := h pre w e suf he j hj
  refine le_trans (card_le_card ?_) hA
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, freeE_mono hP (mem_filter.mp hx).2⟩

/-- Count saturation answers without a bound on the unqueried stage term. -/
theorem delayed_count (fam : List (Term a c)) (δ A : ℕ) (log : List (Step a c))
    (hD : ∀ pre s suf, pre ++ s :: suf = log → isSatStep s = true →
      Φex fam (pre ++ [s]) + δ ≤ Φex fam pre)
    (hC : DelayedCap fam A log) :
    δ * log.countP isSatStep ≤ A * log.countP isStageStep := by
  have inv : ∀ pre suf, pre ++ suf = log → ∀ keep : E a c → Prop,
      (∀ x, keep x → freeE (prefP pre) x) →
      (∀ j, Step.stage j ∈ pre → ((stepX fam (.stage j)).filter keep).card ≤ A) →
      ((prefX fam pre).filter keep).card + δ * pre.countP isSatStep ≤
        A * pre.countP isStageStep := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => intro suf he keep hk hc; simp [prefX]
    | append_singleton pre s ih =>
      intro suf he keep hk hc
      have he' : pre ++ s :: suf = log := by rw [← he]; simp
      simp only [List.countP_append, List.countP_singleton]
      by_cases hs : isSatStep s = true
      · have hbefore : Φex fam pre + δ * pre.countP isSatStep ≤ A * pre.countP isStageStep := by
          refine ih (s :: suf) he' (freeE (prefP pre)) (fun _ h => h) ?_
          cases s with
          | sat w e => exact hC pre w e suf he'
          | _ => simp [isSatStep] at hs
        have hata : isStageStep s = false := by cases s <;> simp_all only [isSatStep, isStageStep,
          Bool.false_eq_true]
        have hsub : ((prefX fam (pre ++ [s])).filter keep).card ≤ Φex fam (pre ++ [s]) := by
          refine card_le_card ?_
          intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hk x (mem_filter.mp hx).2⟩
        have hd := hD pre s suf he' hs
        simp only [hs, hata, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero,
          Nat.mul_add, Nat.mul_one]
        omega
      · have hbefore := ih (s :: suf) he' keep
          (fun x h => freeE_mono (prefP_append pre s) (hk x h))
          (fun j hj => hc j (List.mem_append_left _ hj))
        rw [prefX_append, filter_union]
        have hcard := card_union_le ((prefX fam pre).filter keep) ((stepX fam s).filter keep)
        cases ha : isStageStep s with
        | false =>
          rw [stepX_other fam s ha] at hcard ⊢
          simp [hs] at hcard ⊢
          exact hbefore
        | true =>
          have hA : ((stepX fam s).filter keep).card ≤ A := by
            cases s with
            | stage j => exact hc j (by simp)
            | _ => simp [isStageStep] at ha
          simp [hs, Nat.mul_add]
          omega
  simpa using inv log [] (List.append_nil log) (fun _ => False)
    (by simp) (by simp)

/-- Form used to bound tag 2 in the extended word count. -/
theorem sat_le_stage_delayed (fam : List (Term a c)) (δ A : ℕ) (log : List (Step a c))
    (hA : 0 < A) (hδ : 256 * A ≤ δ)
    (hD : ∀ pre s suf, pre ++ s :: suf = log → isSatStep s = true →
      Φex fam (pre ++ [s]) + δ ≤ Φex fam pre)
    (hC : DelayedCap fam A log) :
    256 * log.countP isSatStep ≤ log.countP isStageStep := by
  apply Nat.le_of_mul_le_mul_left _ hA
  calc
    A * (256 * log.countP isSatStep) = 256 * A * log.countP isSatStep := by ring
    _ ≤ δ * log.countP isSatStep := Nat.mul_le_mul_right _ hδ
    _ ≤ _ := delayed_count fam δ A log hD hC

end TheoremP.Mobius.Stage
