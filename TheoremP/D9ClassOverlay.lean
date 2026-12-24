module

public import TheoremP.D9ClassCodec
public import TheoremP.D9TapeRange

@[expose] public section

/-!
# Overlaying the class encoder on an existing commitment stream

The class reader uses only star slots. Keep all nonstar indices from
the base word, including the commitment indices. This changes neither
the chronological fields nor either pass over the class stream.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {γ ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}

section AnySide
variable {a c : ℕ} (S : TreeSide γ a c (Vtx a c))
    (base enc : WordParamsX γ a c j N₂ L (21 * 2^141 * t))
    (y : Input γ a c (Vtx a c))

/-- Keep the class code only on tag zero. -/
def overlay : WordParamsX γ a c j N₂ L (21 * 2^141 * t) :=
  { enc with cidx := fun v i => if tagAt S v i = 0 then enc.cidx v i else base.cidx v i }

theorem overlay_nonstar (i : Fin j) (hi : tagAt S y i ≠ 0) :
    (overlay S base enc).cidx y i = base.cidx y i :=
  ite_eq_right hi

theorem overlay_commit (i : Fin j) (hi : tagAt S y i = 1) :
    (overlay S base enc).cidx y i = base.cidx y i :=
  overlay_nonstar S base enc y i (by rw [hi]; decide)

theorem overlay_range (hr : ∀ i : Fin j, tagAt S y i = 0 → enc.cidx y i ∈ Set.range (slotMap t)) :
    ∀ i : Fin j, tagAt S y i = 0 → (overlay S base enc).cidx y i ∈ Set.range (slotMap t) := by
  intro i hi
  have he : (overlay S base enc).cidx y i = enc.cidx y i := ite_eq_left hi
  rw [he]
  exact hr i hi

variable (ht : 0 < t)

theorem readStar_overlay (i : Fin j) :
    readStar ht (mkWordX S (overlay S base enc) y) i = readStar ht (mkWordX S enc y) i := by
  unfold readStar
  by_cases hi : tagAt S y i = 0
  · conv_lhs => rw [dite_eq_left (show (mkWordX S (overlay S base enc) y).1 i = 0 from hi)]
    conv_rhs => rw [dite_eq_left (show (mkWordX S enc y).1 i = 0 from hi)]
    exact (show (overlay S base enc).cidx y i = enc.cidx y i from ite_eq_left hi)
  · conv_lhs => rw [dite_eq_right (show (mkWordX S (overlay S base enc) y).1 i ≠ 0 from hi)]
    conv_rhs => rw [dite_eq_right (show (mkWordX S enc y).1 i ≠ 0 from hi)]

theorem readTape_overlay :
    readTape ht (mkWordX S (overlay S base enc) y) = readTape ht (mkWordX S enc y) := by
  unfold readTape
  apply congrArg List.ofFn
  funext i
  by_cases hi : i.val < j
  · simp only [dite_eq_left hi,readStar_overlay]
  · simp only [dite_eq_right hi]

theorem recover_overlay {hj : 2^20*t ≤ j} {d : Feed m b t}
    {fs : List (ClassFrame Jt θ t)} {r : Fin j → ChronoField}
    (h : Recover ht hj (mkWordX S enc y) d fs r) :
    Recover ht hj (mkWordX S (overlay S base enc) y) d fs r := by
  have hr := readTape_overlay S base enc y ht
  refine ⟨h.1,?_,?_⟩
  · unfold readDigits; rw [hr]; exact h.2.1
  · intro pre f post hsplit pending hp he
    unfold decodeFrame
    rw [hr]
    exact h.2.2 pre f post hsplit pending hp he

end AnySide

section Installed

local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input γ (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX γ (n+b) n j N₂ L (21 * 2^141 * t)

variable (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
local notation "S" => TreeSide.ofLog fam wlog used bit rest

/-- The range premise for adding the schedule holds after the overlay.
Tag-one positions need no range restriction. -/
theorem overlay_install_range (ht : 0 < t) (W : Prm) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (y : Y)
    (hlen : ((S).order y.1.1 y.1.2).length = j)
    (hr : ∀ e, (rest y.1.1 y.1.2 e).1 ≠ 0)
    (hc : (collect (layout y)).length = (centersAux (wlog y.1.1 y.1.2).reverse).length) :
    ∀ i : Fin j, tagAt S y i = 0 →
      (overlay S W (install ht W ds layout)).cidx y i ∈ Set.range (slotMap t) :=
  overlay_range S W (install ht W ds layout) y
    (install_range fam wlog used bit rest ht W ds layout y hlen hr hc)

end Installed

section Joint
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j N₂ L (21 * 2^141 * t)

/-- Overlaying before chronological packing yields the same word as
overlaying afterwards. Thus recover_overlay applies directly after
undoing the schedule. -/
theorem overlay_chrono (S : TreeSide Rs (n+b) n (Vtx (n+b) n)) (ht : 0 < t) (hj : 2^20*t ≤ j) (W : Prm) (ds : Y → Feed m b t)
    (layout : Y → List Frm) (records : Y → Fin j → ChronoField) :
    withChrono S (overlay S W (install ht W ds layout)) ht hj records
      (fun y => spill (ds y) ht (layout y) 0 0) =
    overlay S W (joint S W ht hj ds layout records) := rfl

end Joint
end TheoremP.Mobius.Stage.ClassFrame
