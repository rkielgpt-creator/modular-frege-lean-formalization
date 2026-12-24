module

public import TheoremP.D9ScheduleBits

@[expose] public section

/-!
# Routing early-mark counts to the schedule field

Use one separator after each count, padding the last gap with unused
marks. The j separators are strictly increasing positions in Fin (j+a).
Their complement is an a-element set, exactly the schedule alphabet.
The proof permits zero counts, a zero budget, and an empty index set.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical

abbrev MarkCounts (j a : ℕ) := {f : Fin j → ℕ // ∑ i, f i ≤ a}

namespace MarkCounts

variable {j a : ℕ}

def sep (u : MarkCounts j a) (i : Fin j) : Fin (j+a) :=
  ⟨i.val + ∑ k ∈ Iic i, u.val k, by
    have hs : ∑ k ∈ Iic i, u.val k ≤ a :=
      (sum_le_sum_of_subset (subset_univ (Iic i))).trans u.property
    exact Nat.add_lt_add_of_lt_of_le i.isLt hs⟩

theorem sep_strict (u : MarkCounts j a) : StrictMono (sep u) := by
  intro i k hik
  have hs : ∑ x ∈ Iic i, u.val x ≤ ∑ x ∈ Iic k, u.val x := by
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Iic.mpr ((mem_Iic.mp hx).trans hik.le)
  exact Nat.add_lt_add_of_lt_of_le (show i.val < k.val from hik) hs

def bars (u : MarkCounts j a) := univ.image (sep u)

lemma bars_card (u : MarkCounts j a) : (bars u).card = j := by
  rw [bars, card_image_of_injective _ (sep_strict u).injective,card_univ,Fintype.card_fin]

lemma bars_injective : Function.Injective (bars (j := j) (a := a)) := by
  intro u v he
  have hu : sep u = (bars u).orderEmbOfFin (bars_card u) :=
    orderEmbOfFin_unique (bars_card u) (fun i => mem_image_of_mem _ (mem_univ i)) (sep_strict u)
  have hv : sep v = (bars u).orderEmbOfFin (bars_card u) := by
    refine orderEmbOfFin_unique (bars_card u) ?_ (sep_strict v)
    intro i
    rw [he]
    exact mem_image_of_mem _ (mem_univ i)
  have hp (i : Fin j) : ∑ x ∈ Iic i, u.val x = ∑ x ∈ Iic i, v.val x :=
    Nat.add_left_cancel (congrArg Fin.val (congrFun (hu.trans hv.symm) i))
  apply Subtype.ext
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hr : ∑ x ∈ (Iic i).erase i, u.val x = ∑ x ∈ (Iic i).erase i, v.val x := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hne,hle⟩ := mem_erase.mp hx
      exact ih x (lt_of_le_of_ne (mem_Iic.mp hle) hne)
    have hi := hp i
    have hm : i ∈ Iic i := mem_Iic.mpr le_rfl
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ v.val hm, hr] at hi
    exact Nat.add_right_cancel hi

def code (u : MarkCounts j a) : Schedule j a :=
  ⟨(bars u)ᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl,Fintype.card_fin,bars_card]; omega⟩⟩

theorem code_injective : Function.Injective (code (j := j) (a := a)) := by
  intro u v h
  have hc : (bars u)ᶜ = (bars v)ᶜ := congrArg Subtype.val h
  exact bars_injective (compl_injective hc)

end MarkCounts

/-- The budget is an upper bound. The encoder never needs to specify
the amount of unused padding separately. -/
def scheduleEmb (j a : ℕ) : MarkCounts j a ↪ Schedule j a :=
  ⟨MarkCounts.code,MarkCounts.code_injective⟩

def readSchedule {j a : ℕ} (s : Schedule j a) : Option (MarkCounts j a) :=
  if h : ∃ u, scheduleEmb j a u = s then some h.choose else none

theorem readSchedule_correct {j a : ℕ} (u : MarkCounts j a) :
    readSchedule (scheduleEmb j a u) = some u := by
  have h : ∃ v, scheduleEmb j a v = scheduleEmb j a u := ⟨u,rfl⟩
  rw [readSchedule,dite_eq_left h]
  exact congrArg some ((scheduleEmb j a).injective h.choose_spec)

end TheoremP.Mobius.Deferred
