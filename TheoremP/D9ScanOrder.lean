module

public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
An ordered sweep of a finite candidate set. The key is injective on the
whole universe. Restricting the universe after the order is fixed does
not change the first surviving candidate when the original minimum survives.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical
variable {α : Type} (f : α → ℕ) (hf : Function.Injective f)

def scanOrder (hf : Function.Injective f) (s : Finset α) : List α :=
  letI : LinearOrder α := LinearOrder.lift' f hf
  s.sort

theorem scanOrder_mem {s : Finset α} {x : α} : x ∈ scanOrder f hf s ↔ x ∈ s := by
  let : LinearOrder α := LinearOrder.lift' f hf
  exact Finset.mem_sort (fun a b : α => a ≤ b)

theorem scanOrder_pairwise (s : Finset α) :
    (scanOrder f hf s).Pairwise (fun a b => f a ≤ f b) := by
  let : LinearOrder α := LinearOrder.lift' f hf
  exact Finset.pairwise_sort s (fun a b : α => a ≤ b)

theorem scanOrder_nodup (s : Finset α) : (scanOrder f hf s).Nodup := by
  let : LinearOrder α := LinearOrder.lift' f hf
  exact Finset.sort_nodup s (fun a b : α => a ≤ b)

include hf in
theorem find_first_of_minimum (q : α → Bool) (z : α) (hz : q z = true)
    (hmin : ∀ x, q x = true → f z ≤ f x) :
    ∀ l : List α, l.Pairwise (fun a b => f a ≤ f b) → z ∈ l → l.find? q = some z
  | [], _, h => by simp at h
  | x :: l, hp, h => by
    obtain ⟨hp', hp''⟩ := List.pairwise_cons.1 hp
    by_cases hq : q x = true
    · have he : x = z := by
        rcases List.mem_cons.1 h with he | hl
        · exact he.symm
        · exact hf (le_antisymm (hp' z hl) (hmin x hq))
      rw [List.find?_cons, hq, he]
    · have hl : z ∈ l := (List.mem_cons.1 h).resolve_left (fun he => hq (he ▸ hz))
      rw [List.find?_cons, Bool.eq_false_iff.mpr hq]
      exact find_first_of_minimum q z hz hmin l hp'' hl

end TheoremP.Mobius.Stage
