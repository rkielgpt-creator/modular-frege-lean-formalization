module

public import TheoremP.D9SplitSlot
public import TheoremP.D9Enc

@[expose] public section

/-!
# Installing the terminal block allowance in the five metadata bits

For a D9 word of length j at least 2^20 t, the fifth metadata bit at
each position suffices to identify a terminal interruption, record its
block length, and carry all 50t extra 99-bit groups. The other four
metadata bits are arbitrary, the seed bit is unchanged, and no index
range changes. This is an adapter for mkWordX, not a stage decoder.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.BlockCode

variable {γ : Type} {a c t j N₂ L Q : ℕ}

/-- None for no interruption. Otherwise the terminal block has at most
100 t answers, by the original query length bound. -/
abbrev TerminalBlock (t : ℕ) := Option (Fin (100*t + 1) × (Fin (50*t) → PackDigit))

def terminalBits (ht : 0 < t) (hj : 2^20*t ≤ j) : TerminalBlock t ↪ (Fin j → Bool) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [TerminalBlock, PackDigit, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  have h₁ : 100*t + 1 ≤ 2^(100*t) := Nat.lt_two_pow_self
  have h₂ := Nat.mul_le_mul_right (2^(99*(50*t))) h₁
  rw [← pow_add] at h₂
  have h₃ : 2^(100*t + 99*(50*t) + 1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h₃
  have hp : 0 < 2^(100*t + 99*(50*t)) := by positivity
  omega

def metaPair : Fin 16 × Bool ≃ Fin 32 :=
  Fintype.equivOfCardEq (by simp)

def atEdge (seq : List (E a c)) (f : Fin j → Fin 32) (e : E a c) : Fin 32 :=
  if h : seq.idxOf e < j then f ⟨_,h⟩ else 0

lemma atEdge_read (seq : List (E a c)) (f : Fin j → Fin 32) (hnd : seq.Nodup)
    (hlen : seq.length = j) (i : Fin j) :
    atEdge seq f (getElem seq i.1 (by rw [hlen]; exact i.2)) = f i := by
  unfold atEdge
  simp only [hnd.idxOf_getElem, dite_eq_left i.isLt]

variable (S : TreeSide γ a c (Vtx a c)) (Wp : WordParamsX γ a c j N₂ L Q)
    (ht : 0 < t) (hj : 2^20*t ≤ j)
    (meta4 : Input γ a c (Vtx a c) → Fin j → Fin 16)
    (extra : Input γ a c (Vtx a c) → TerminalBlock t)

/-- Install the four control bits and the per-position terminal bit.
The parameters ex, res, partner and cidx are inherited verbatim. -/
def withTerminal : WordParamsX γ a c j N₂ L Q :=
  { Wp with bits := fun y => atEdge (S.order y.1.1 y.1.2) (fun i =>
      metaPair (meta4 y i, terminalBits ht hj (extra y) i)) }

def readTerminal (w : WordX j N₂ L Q) : TerminalBlock t :=
  Function.invFun (terminalBits ht hj)
    (fun i => (metaPair.symm (w.2.1.1 i).1).2)

theorem withTerminal_read (y : Input γ a c (Vtx a c))
    (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length = j)
    (i : Fin j) :
    let w := mkWordX S (withTerminal S Wp ht hj meta4 extra) y
    (metaPair.symm (w.2.1.1 i).1 = (meta4 y i, terminalBits ht hj (extra y) i)) ∧
    (w.2.1.1 i).2 = ((mkWordX S Wp y).2.1.1 i).2 := by
  have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
  simp only [mkWordX, mkWord, withTerminal, List.getElem?_eq_getElem hi,
    atEdge_read _ _ hnd hlen i, Equiv.symm_apply_apply, and_self]

theorem readTerminal_correct (y : Input γ a c (Vtx a c))
    (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length = j) :
    readTerminal ht hj (mkWordX S (withTerminal S Wp ht hj meta4 extra) y) = extra y := by
  unfold readTerminal
  have hbits :
    (fun i => (metaPair.symm
      ((mkWordX S (withTerminal S Wp ht hj meta4 extra) y).2.1.1 i).1).2) =
    terminalBits ht hj (extra y) :=
    funext fun i => congrArg Prod.snd (withTerminal_read S Wp ht hj meta4 extra y hnd hlen i).1
  rw [hbits]
  exact Function.leftInverse_invFun (terminalBits ht hj).injective _

/-- The numeric word test depends only on the tags. -/
theorem withTerminal_words (y : Input γ a c (Vtx a c)) :
    mkWordX S (withTerminal S Wp ht hj meta4 extra) y ∈ wordsX j N₂ L Q ↔
    mkWordX S Wp y ∈ wordsX j N₂ L Q := by
  simp only [wordsX, words, mem_filter, mem_univ, true_and, mem_sigma]
  rfl

end TheoremP.Mobius.Deferred
