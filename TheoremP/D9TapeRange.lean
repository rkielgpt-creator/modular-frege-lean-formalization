module

public import TheoremP.D9ClassRead

@[expose] public section

/-!
# The split stream uses only the raw slot alphabet

The schedule encoder can place one extra base-five digit at every
position by re-encoding the raw slot. This also holds for early marks
and for the paid positions of an interrupted final frame.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}

theorem tape_range (d : Feed m b t) (ht : 0 < t) (fs : List (ClassFrame Jt θ t))
    (r o : ℕ) : ∀ w ∈ tape d ht fs r o, ∃ u, slotMap t u = w := by
  induction fs generalizing r o with
  | nil => simp [tape]
  | cons f fs ih =>
    intro w hw
    rw [tape] at hw
    rcases List.mem_append.mp hw with h | h
    · rw [row] at h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      simp only [pack,splitEncode,blockSlots]
      exact ⟨_,rfl⟩
    · exact ih _ _ w h


section Physical
variable {n j N₂ L : ℕ} {γ : Type}
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input γ (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX γ (n+b) n j N₂ L (21 * 2^141 * t)
variable (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
local notation "S" => TreeSide.ofLog fam wlog used bit rest

theorem install_range (ht : 0 < t) (W : Prm) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (y : Y)
    (hlen : ((S).order y.1.1 y.1.2).length = j)
    (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (hc : (collect (layout y)).length = (centersAux (wlog y.1.1 y.1.2).reverse).length) :
    ∀ i : Fin j, tagAt S y i = 0 → (install ht W ds layout).cidx y i ∈ Set.range (slotMap t) := by
  let xs := logStars (wlog y.1.1 y.1.2).reverse
  let zeroPos := univ.filter fun i : Fin j => tagAt S y i = 0
  have hcnt : zeroPos.card = xs.length :=
    (tagCount_tagAt S y hlen 0).trans
      (congrArg List.length (withTag_zero_ofLog fam wlog used bit rest y hr))
  have hsize : xs.length ≤ j := by
    rw [← hcnt]
    simpa using card_le_univ zeroPos
  have he : univ.map (Fin.castLEEmb hsize) = zeroPos := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_map,card_univ,Fintype.card_fin,hcnt])
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,tagAt_star fam wlog used bit rest y (Fin.castLEEmb hsize k) k.isLt⟩
  intro i hi
  have hz : i ∈ zeroPos := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [← he] at hz
  obtain ⟨k,_,rfl⟩ := mem_map.mp hz
  have htape : k.val < (tape (ds y) ht (layout y) 0 0).length := by
    rw [tape_length,hc,← logStars_length]
    exact k.isLt
  change slotAt ht (tape (ds y) ht (layout y) 0 0) k.val ∈ Set.range (slotMap t)
  simp only [slotAt,List.getElem?_eq_getElem htape,Option.getD_some]
  exact tape_range (ds y) ht (layout y) 0 0 _ (List.getElem_mem htape)

end Physical

end TheoremP.Mobius.Stage.ClassFrame
