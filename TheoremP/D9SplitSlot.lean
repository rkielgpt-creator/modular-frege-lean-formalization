module

public import TheoremP.D9BlockCode

@[expose] public section

/-!
# D9 block codes with marks readable before class reconstruction

Private proof-complexity project, H10. Each star slot can carry either
a dense index and orientation or one digit of the center data, together
with two answer bits and a further 99 bits. The slot map is independent
of the term, its populations, and even the block length. This keeps the
marks available when scanning for the term. Only the second decoder,
which reads the unmarked centers, requires the populations.

If a last block ends on a discarded answer, its number of free selected
vertices need not be bounded by twice the number of logged answers.
The encoder allows additional space for this case. At most 50t extra
groups of 99 bits fit in one metadata bit per position since j ≥ 2^20 t.
-/

noncomputable section
namespace TheoremP.Mobius.BlockCode
open Finset Classical

variable {α : Type} [Fintype α] [DecidableEq α] {B a t z : ℕ}

abbrev MarkDigit (t : ℕ) := Fin (819200 * t) × Bool
abbrev CenterDigit (t : ℕ) := Fin (2^36 * t)
abbrev PackDigit := Fin (2^99)
abbrev RawSlot (t : ℕ) := (MarkDigit t ⊕ CenterDigit t) × Fin 4 × PackDigit
abbrev RegSlot (t : ℕ) := Fin (21 * 2^141 * t)

/-- A slot map independent of the stage, term and all class data. -/
def slotMap (t : ℕ) : RawSlot t ↪ RegSlot t := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [RawSlot, MarkDigit, CenterDigit, PackDigit, RegSlot, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Read a raw digit, including the orientation of any mark. -/
def unpackSlot (t : ℕ) (w : RegSlot t) : Option (RawSlot t) :=
  if h : ∃ x, slotMap t x = w then some h.choose else none

theorem unpack_slotMap (x : RawSlot t) : unpackSlot t (slotMap t x) = some x := by
  unfold unpackSlot
  have h : ∃ y, slotMap t y = slotMap t x := ⟨x,rfl⟩
  rw [dite_eq_left h]
  exact congrArg some ((slotMap t).injective h.choose_spec)

/-- A buffer for the center data of a block with a answers, mark mask M,
and z additional groups of bits. For a completed block take z = 0. -/
abbrev Buffer (t z : ℕ) {a : ℕ} (M : Finset (Fin a)) :=
  ((↥(univ \ M)) → CenterDigit t) × (Fin a → PackDigit) × (Fin z → PackDigit)

theorem buffer_card (t z : ℕ) (M : Finset (Fin a)) :
    Fintype.card (Buffer t z M) = (2^36 * t)^(a - M.card) * ((2^99)^a * (2^99)^z) := by
  simp only [Buffer, CenterDigit, PackDigit, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset (subset_univ M), card_univ]

/-- Fit the population-dependent code into the unmarked digits and the
fixed-size bit groups. The population budget is 2 R (a + z). -/
theorem center_buffer_bound (pop : Fin B → Finset α) (t z : ℕ)
    (M : Finset (Fin a)) (hB : B ≤ 96 * (a + z)) :
    (centerData pop (2 * (2^36 * t) * (a+z)) (a - M.card)).card ≤
      Fintype.card (Buffer t z M) := by
  rw [buffer_card]
  have h := centerData_bound pop (2^36 * t) (a+z) (a-M.card)
  have he : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hex : Real.exp (2 * ((a+z : ℕ) : ℝ)) ≤ (2^3 : ℝ)^(a+z) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by norm_num; exact he) _
  have hpow : (2:ℝ)^B ≤ (2^96)^(a+z) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hB
  have hfit : ((centerData pop (2 * (2^36 * t) * (a+z)) (a - M.card)).card : ℝ) ≤
      (((2^36 * t : ℕ) : ℝ)^(a - M.card)) * ((2^99:ℝ)^a * (2^99:ℝ)^z) := by
    refine h.trans ?_
    calc
      _ ≤ (2^96:ℝ)^(a+z) *
          (((2^36 * t : ℕ) : ℝ)^(a - M.card) * (2^3:ℝ)^(a+z)) := by gcongr
      _ = _ := by
        rw [mul_left_comm, ← mul_pow, ← pow_add, ← pow_add]
  exact_mod_cast hfit

def centerBuffer (pop : Fin B → Finset α) (t z : ℕ)
    (M : Finset (Fin a)) (hB : B ≤ 96 * (a + z)) :
    ↥(centerData pop (2 * (2^36 * t) * (a+z)) (a - M.card)) ↪ Buffer t z M :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe]; exact center_buffer_bound pop t z M hB))


/-- The raw mark data of one slot are accessible before any population
is supplied, including before its stage term is found. -/
def earlyMark (t : ℕ) (w : RegSlot t) : Option (MarkDigit t) :=
  match unpackSlot t w with
  | some (.inl d, _) => some d
  | _ => none

def blockSlots (M : Finset (Fin a)) (marks : M → MarkDigit t)
    (bits : Fin a → Fin 4) (buf : Buffer t z M) :
    (Fin a → RegSlot t) × (Fin z → PackDigit) :=
  (fun i => slotMap t
    (if hi : i ∈ M then .inl (marks ⟨i,hi⟩)
      else .inr (buf.1 ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩), bits i, buf.2.1 i), buf.2.2)

theorem earlyMark_slots (M : Finset (Fin a)) (marks : M → MarkDigit t)
    (bits : Fin a → Fin 4) (buf : Buffer t z M) (i : Fin a) :
    earlyMark t ((blockSlots M marks bits buf).1 i) =
      if hi : i ∈ M then some (marks ⟨i,hi⟩) else none := by
  simp only [blockSlots, earlyMark, unpack_slotMap]
  by_cases hi : i ∈ M <;> simp [hi]

theorem mask_slots (M : Finset (Fin a)) (marks : M → MarkDigit t)
    (bits : Fin a → Fin 4) (buf : Buffer t z M) :
    (univ.filter fun i => (earlyMark t ((blockSlots M marks bits buf).1 i)).isSome) = M := by
  ext i
  simp only [mem_filter, mem_univ, true_and, earlyMark_slots]
  by_cases hi : i ∈ M <;> simp [hi]

theorem blockSlots_inj (M : Finset (Fin a)) (m₁ m₂ : M → MarkDigit t)
    (b₁ b₂ : Fin a → Fin 4) (p₁ p₂ : Buffer t z M)
    (h : blockSlots M m₁ b₁ p₁ = blockSlots M m₂ b₂ p₂) :
    m₁ = m₂ ∧ b₁ = b₂ ∧ p₁ = p₂ := by
  have hslot (i : Fin a) := (slotMap t).injective
    (congrFun (congrArg Prod.fst h) i)
  simp only [Prod.mk.injEq] at hslot
  have htail : p₁.2.2 = p₂.2.2 := (Prod.mk.inj h).2
  refine ⟨?_, funext fun i => (hslot i).2.1, Prod.ext ?_
    (Prod.ext (funext fun i => (hslot i).2.2) htail)⟩
  · funext i
    have h' := (hslot i).1
    simp only [dite_eq_left i.property, Sum.inl.injEq] at h'
    exact h'
  · funext i
    have h' := (hslot i).1
    simp only [dite_eq_right (mem_sdiff.mp i.property).2, Sum.inr.injEq] at h'
    exact h'

/-- The single terminal block can use one extra bit per position of the
entire word. This also handles an interrupted block with only one answer. -/
def lastBuffer {j t : ℕ} (hj : 2^20 * t ≤ j) : (Fin (50*t) → PackDigit) ↪ (Fin j → Bool) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun, PackDigit, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The data domain for a completed block (z = 0) and a possibly
interrupted last block (z = 50 t). -/
abbrev SplitData (pop : Fin B → Finset α) (a t z : ℕ) :=
  Σ M : Finset (Fin a), ↥(centerData pop (2 * (2^36 * t) * (a+z)) (a - M.card)) ×
    ((M → MarkDigit t) × (Fin a → Fin 4))

def splitEncode (pop : Fin B → Finset α) (a t z : ℕ) (hB : B ≤ 96 * (a+z))
    (d : SplitData pop a t z) : (Fin a → RegSlot t) × (Fin z → PackDigit) :=
  blockSlots d.1 d.2.2.1 d.2.2.2 (centerBuffer pop t z d.1 hB d.2.1)

theorem split_read_mark (pop : Fin B → Finset α) (a t z : ℕ) (hB : B ≤ 96 * (a+z))
    (d : SplitData pop a t z) (i : Fin a) :
    earlyMark t ((splitEncode pop a t z hB d).1 i) =
      if hi : i ∈ d.1 then some (d.2.2.1 ⟨i,hi⟩) else none :=
  earlyMark_slots _ _ _ _ _

theorem splitEncode_injective (pop : Fin B → Finset α) (a t z : ℕ) (hB : B ≤ 96 * (a+z)) :
    Function.Injective (splitEncode pop a t z hB) := by
  rintro ⟨M, d, m, b⟩ ⟨M', d', m', b'⟩ h
  change blockSlots M m b (centerBuffer pop t z M hB d) =
    blockSlots M' m' b' (centerBuffer pop t z M' hB d') at h
  have hm : M = M' := by
    have hh := mask_slots M m b (centerBuffer pop t z M hB d)
    rw [h, mask_slots] at hh
    exact hh.symm
  subst M'
  obtain ⟨rfl, rfl, heq⟩ := blockSlots_inj _ _ _ _ _ _ _ h
  have hh := (centerBuffer pop t z M hB).injective heq
  subst d'
  rfl

def splitDecode (pop : Fin B → Finset α) (a t z : ℕ) (hB : B ≤ 96 * (a+z))
    (w : (Fin a → RegSlot t) × (Fin z → PackDigit)) : Option (SplitData pop a t z) :=
  if h : ∃ d, splitEncode pop a t z hB d = w then some h.choose else none

theorem splitDecode_encode (pop : Fin B → Finset α) (a t z : ℕ) (hB : B ≤ 96 * (a+z))
    (d : SplitData pop a t z) :
    splitDecode pop a t z hB (splitEncode pop a t z hB d) = some d := by
  unfold splitDecode
  have h : ∃ x, splitEncode pop a t z hB x = splitEncode pop a t z hB d := ⟨d,rfl⟩
  rw [dite_eq_left h]
  exact congrArg some (splitEncode_injective pop a t z hB h.choose_spec)

end TheoremP.Mobius.BlockCode
