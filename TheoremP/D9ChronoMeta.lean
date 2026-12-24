module

public import TheoremP.D9SplitWord

@[expose] public section

/-!
# Chronological data and a terminal block in the metadata stream

There are twelve possible discoveries, distinguished by answer type,
membership in the seed, and activation. The sequence can run in stage
order even though the word enumerates stars first. One additional bit
marks an end of a group. Three such records and a terminal bit fit into
three metadata slots. No use is made of the seed bit attached to a slot.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.BlockCode

variable {γ : Type} {a c t j N₂ L Q : ℕ}

/-- The summands are star, commitment, saturation, and residual. For
star and saturation the three values mean off-seed, seed inactive and
seed active. The commitment is in the seed. For the residual summand
the extra value is an absent edge selected into the support. -/
abbrev ChronoRole := Fin 3 ⊕ Bool ⊕ Fin 3 ⊕ Fin 4
abbrev ChronoField := Bool × ChronoRole

def chronoTag : ChronoRole → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

theorem chronoField_card : Fintype.card ChronoField = 24 := by
  simp only [ChronoField, ChronoRole, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]

theorem terminalBlock_card_le (t : ℕ) :
    Fintype.card (TerminalBlock t) ≤ 2^(100*t + 99*(50*t) + 1) := by
  simp only [TerminalBlock, PackDigit, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  have h₁ : 100*t + 1 ≤ 2^(100*t) := Nat.lt_two_pow_self
  have h₂ := Nat.mul_le_mul_right (2^(99*(50*t))) h₁
  rw [← pow_add] at h₂
  rw [pow_succ]
  have hp : 0 < 2^(100*t + 99*(50*t)) := by positivity
  omega

/-- One bit for each three positions carries the entire interruption
record and its extra groups, even with 24 choices at every position. -/
theorem chrono_capacity (ht : 0 < t) (hj : 2^20*t ≤ j) :
    Fintype.card ((Fin j → ChronoField) × TerminalBlock t) ≤ Fintype.card (Fin j → Fin 32) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, chronoField_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let d := 100*t + 99*(50*t) + 1
  have hd : 3*d ≤ j := by unfold d; omega
  refine (Nat.mul_le_mul_left _ (terminalBlock_card_le t)).trans ?_
  change 24^j * 2^d ≤ 32^j
  calc
    _ = 24^(j-3*d) * (24^3 * 2)^d := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    _ ≤ 32^(j-3*d) * (32^3)^d :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hd]

def chronoBits (ht : 0 < t) (hj : 2^20*t ≤ j) :
    ((Fin j → ChronoField) × TerminalBlock t) ↪ (Fin j → Fin 32) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (chrono_capacity ht hj))

variable (S : TreeSide γ a c (Vtx a c)) (Wp : WordParamsX γ a c j N₂ L Q)
    (ht : 0 < t) (hj : 2^20*t ≤ j)
    (records : Input γ a c (Vtx a c) → Fin j → ChronoField)
    (extra : Input γ a c (Vtx a c) → TerminalBlock t)

/-- The index fields and star payloads are those already in Wp. -/
def withChrono : WordParamsX γ a c j N₂ L Q :=
  { Wp with
    bits := fun y => atEdge (S.order y.1.1 y.1.2) (chronoBits ht hj (records y, extra y)) }

def readChrono (w : WordX j N₂ L Q) : (Fin j → ChronoField) × TerminalBlock t :=
  Function.invFun (chronoBits ht hj) (fun i => (w.2.1.1 i).1)

theorem readChrono_correct (y : Input γ a c (Vtx a c))
    (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length = j) :
    readChrono ht hj (mkWordX S (withChrono S Wp ht hj records extra) y) =
      (records y, extra y) := by
  unfold readChrono
  have he : (fun i => ((mkWordX S (withChrono S Wp ht hj records extra) y).2.1.1 i).1) =
      chronoBits ht hj (records y, extra y) := by
    funext i
    have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
    simp only [mkWordX, mkWord, withChrono, List.getElem?_eq_getElem hi,
      atEdge_read _ _ hnd hlen i]
  rw [he]
  exact Function.leftInverse_invFun (chronoBits ht hj).injective _

theorem withChrono_words (y : Input γ a c (Vtx a c)) :
    mkWordX S (withChrono S Wp ht hj records extra) y ∈ wordsX j N₂ L Q ↔
      mkWordX S Wp y ∈ wordsX j N₂ L Q := by
  simp only [wordsX, words, mem_filter, mem_univ, true_and, mem_sigma]
  rfl

end TheoremP.Mobius.Deferred
