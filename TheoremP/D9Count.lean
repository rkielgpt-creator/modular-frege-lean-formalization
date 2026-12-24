module

public import TheoremP.CommonWeight
public import TheoremP.SwitchCodeCount

@[expose] public section

/-!
# Item 2 of the unrestricted `6d−9` port: the count (numeric part and averaging)

Port list: `audits/unrestricted-6d9-audit-2.md` §3, item 2 ("Count"), for the write-up
team's count (`MixedSwitching.md`, section "Count", the operative note per
`audits/base-ratio-read.md`; same count as `DeferredActivation.md`).  `x = C₄/K ≤ 3c` holds for
`K ≥ 2^156` (`audits/base-ratio-read.md`).  This file holds the parts of the count that
do not depend on the tree or on the decoder.

* `word_weight`: one composition `j = a + b₀ + e + u` of a support size.  With
  `c = 2^−12`, `C₄/K ≤ 3c` and `e ≤ 16c(j+1)`:
  `2^{8j}·(C₄/K)^{a+b₀}·(3c)^u·6^e ≤ 2·(1/5)^j`.  This is the note's
  "less than `2^{−2j}`" with the polynomial factor kept outside.
* `cube_fifth`, `series_cube`: `(j+1)^3·(1/5)^j ≤ 160·(1/4)^j`, and the sum over
  `k ≤ j ≤ k + D` is `≤ 320·(1/4)^k`; `(j+1)^3` bounds the number of compositions.
* `choose_low`: the averaging of Bridge, for **any** support families.  If on average over
  the restrictions every family has at most `L·c_j` supports of size `j` (weighted by
  `(3/n)^j`), with `L ≤ 2|Ω|` and `|I|·Σ c_j ≤ 1/200`, one restriction has total weight
  `≤ 1/100` for the union of all families.  Same proof as `choose_support`
  (`CommonWeight.lean`), with the slice count as a hypothesis.
* `card_le_prod_of_prefix`: transcripts whose `i`-th symbol, given the prefix, has at most
  `r i` values number at most `∏ r i` (the note's pathwise product bound).
* `choose_deferred`: the two put together at `θ = 1/4`, `c_j = Q·(1/4)^j`.

Not here: the decoder (that the supports of the deferred-activation trees, items 3 and 4,
admit the note's code), which supplies the hypothesis `hslice` of `choose_low`.

Written by the constant seat (thread "Shrink the constant in the formal bound", account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Graded.Tail

/-! ### One composition -/

/-- **The weight of one composition.**  `x` stands for `C₄/K`, `3/4096 = 3c` with
`c = 2^−12`. -/
theorem word_weight {a b e u j : ℕ} (hj : j = a + b + e + u) (he : 256 * e ≤ j + 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3/4096) :
    (2:ℝ)^(8*j) * x^(a+b) * (3/4096)^u * 6^e ≤ 2 * (1/5)^j := by
  have h1 : (2:ℝ)^(8*j) * x^(a+b) * (3/4096)^u * 6^e ≤
      (2:ℝ)^(8*j) * (3/4096)^(a+b) * (3/4096)^u * 6^e := by
    gcongr
  refine h1.trans ?_
  have h2 : (2:ℝ)^(8*j) * (3/4096)^(a+b) * (3/4096)^u * 6^e = (3/16)^j * 8192^e := by
    have hj' : j = (a+b+u) + e := by omega
    have e1 : (2:ℝ)^(8*j) = 256^(a+b+u) * 256^e := by
      rw [pow_mul, hj', pow_add]; norm_num
    have e2 : (3/16:ℝ)^j * 8192^e = (256*(3/4096))^(a+b+u) * (256*6)^e := by
      rw [hj', pow_add, mul_assoc, ← mul_pow (3/16:ℝ) 8192 e]; norm_num
    rw [e1, e2, mul_pow, mul_pow, pow_add (3/4096:ℝ) (a+b) u]
    ring
  rw [h2]
  -- raise to the 256th power
  have hA : 0 ≤ (3/16 : ℝ)^j * 8192^e := by positivity
  have hB : 0 ≤ 2 * (1/5 : ℝ)^j := by positivity
  refine (pow_le_pow_iff_left₀ hA hB (by norm_num : (256:ℕ) ≠ 0)).mp ?_
  have hc : ((3/16 : ℝ)^256 * 8192) ≤ (1/5)^256 := by norm_num
  calc ((3/16 : ℝ)^j * 8192^e)^256 = ((3/16 : ℝ)^256)^j * 8192^(256*e) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ ((3/16 : ℝ)^256)^j * 8192^(j+1) := by
        gcongr
        · norm_num
    _ = 8192 * ((3/16 : ℝ)^256 * 8192)^j := by rw [mul_pow, pow_succ]; ring
    _ ≤ 8192 * ((1/5 : ℝ)^256)^j := by gcongr
    _ ≤ 2^256 * ((1/5 : ℝ)^256)^j := by gcongr; norm_num
    _ = (2 * (1/5 : ℝ)^j)^256 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf

/-! ### The series over support sizes -/

lemma cube_fifth_small (j : ℕ) (hj : j ≤ 14) :
    ((j:ℝ)+1)^3 * (1/5)^j ≤ 160 * (1/4)^j := by
  interval_cases j <;> norm_num

lemma cube_fifth (j : ℕ) : ((j:ℝ)+1)^3 * (1/5)^j ≤ 160 * (1/4)^j := by
  induction j with
  | zero => norm_num
  | succ i ih =>
    by_cases hi : i + 1 ≤ 14
    · exact cube_fifth_small _ hi
    · have hi' : (14:ℝ) ≤ i := by exact_mod_cast (by omega : 14 ≤ i)
      have hstep : (((i+1:ℕ):ℝ)+1)^3 ≤ (5/4) * (((i:ℝ)+1)^3) := by
        push_cast
        nlinarith [sq_nonneg ((i:ℝ)+1), mul_pos (by linarith : (0:ℝ) < (i:ℝ)+1)
          (by linarith : (0:ℝ) < (i:ℝ)+1)]
      calc (((i+1:ℕ):ℝ)+1)^3 * (1/5)^(i+1)
          ≤ (5/4) * (((i:ℝ)+1)^3) * (1/5)^(i+1) := by gcongr
        _ = (1/4) * (((i:ℝ)+1)^3 * (1/5)^i) := by rw [pow_succ]; ring
        _ ≤ (1/4) * (160 * (1/4)^i) := by gcongr
        _ = 160 * (1/4)^(i+1) := by rw [pow_succ]; ring

lemma series_quarter (k D : ℕ) :
    (∑ i ∈ range (D+1), ((1:ℝ)/4)^(k+i)) ≤ 2 * (1/4)^k := by
  have h : (∑ i ∈ range (D+1), ((1:ℝ)/4)^i) ≤ 2 := by
    have h' := geom_sum_mul ((1:ℝ)/4) (D+1)
    have h0 : 0 ≤ ((1:ℝ)/4)^(D+1) := by positivity
    linarith only [h', h0]
  simp_rw [pow_add]
  rw [← mul_sum]
  calc _ ≤ ((1:ℝ)/4)^k * 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The sum of `(j+1)^3·(1/5)^j` over `k ≤ j ≤ k + D`. -/
theorem series_cube (k D : ℕ) :
    (∑ i ∈ range (D+1), (((k+i:ℕ):ℝ)+1)^3 * (1/5)^(k+i)) ≤ 320 * (1/4)^k := by
  calc _ ≤ ∑ i ∈ range (D+1), 160 * ((1:ℝ)/4)^(k+i) :=
        sum_le_sum fun i _ => cube_fifth (k+i)
    _ = 160 * ∑ i ∈ range (D+1), ((1:ℝ)/4)^(k+i) := by rw [mul_sum]
    _ ≤ 160 * (2 * (1/4)^k) := by gcongr; exact series_quarter k D
    _ = _ := by ring

/-! ### Averaging over the restrictions -/

variable {γ ι : Type} {m n : ℕ}

lemma weight_biUnion_any (I : Finset ι) (F : ι → Finset (Finset (E m n))) :
    weightSum (I.biUnion F) ≤ ∑ i ∈ I, weightSum (F i) := by
  induction I using Finset.induction_on with
  | empty => simp [weightSum]
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h : weightSum (F i ∪ I.biUnion F) + weightSum (F i ∩ I.biUnion F) =
        weightSum (F i) + weightSum (I.biUnion F) := by
      unfold weightSum
      exact sum_union_inter
    have h0 : 0 ≤ weightSum (F i ∩ I.biUnion F) :=
      sum_nonneg (fun _ _ => by positivity)
    linarith only [h, h0, ih]

/-- **One restriction for all families**, from an averaged slice count of any shape. -/
theorem choose_low (Ω : Finset γ) (hΩ : Ω.Nonempty) (I : Finset ι)
    (U : γ → ι → Finset (Finset (E m n))) (k D : ℕ)
    (hsz : ∀ ρ ∈ Ω, ∀ i ∈ I, ∀ T ∈ U ρ i, k ≤ T.card ∧ T.card ≤ k + D)
    (c : ℕ → ℝ) (L : ℝ) (hL : L ≤ 2 * Ω.card) (hL0 : 0 ≤ L)
    (hslice : ∀ i ∈ I, ∀ j, (∑ ρ ∈ Ω, (((U ρ i).filter (fun T => T.card = j)).card : ℝ) *
      (3/(n:ℝ))^j) ≤ L * c j)
    (hsum : (I.card : ℝ) * (∑ i ∈ range (D+1), c (k+i)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum (I.biUnion (U ρ)) ≤ 1/100 := by
  have hsplit : ∀ ρ ∈ Ω, ∀ i ∈ I, weightSum (U ρ i) =
      ∑ j ∈ range (D+1), (((U ρ i).filter (fun T => T.card = k+j)).card : ℝ) *
        (3/(n:ℝ))^(k+j) := by
    intro ρ hρ i hi
    have h : ∀ T ∈ U ρ i, T.card - k ∈ range (D+1) := by
      intro T hT
      have := hsz ρ hρ i hi T hT
      exact mem_range.mpr (by omega)
    rw [weightSum, ← sum_fiberwise_of_maps_to (g := fun T => T.card - k) h]
    refine sum_congr rfl fun j _ => ?_
    have hf : (U ρ i).filter (fun T => T.card - k = j) =
        (U ρ i).filter (fun T => T.card = k + j) := by
      refine filter_congr fun T hT => ?_
      have := hsz ρ hρ i hi T hT
      omega
    rw [hf, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun T hT => ?_
    rw [(mem_filter.mp hT).2]
  have one (i) (hi : i ∈ I) :
      (∑ ρ ∈ Ω, weightSum (U ρ i)) ≤ L * ∑ j ∈ range (D+1), c (k+j) := by
    calc
      _ = ∑ ρ ∈ Ω, ∑ j ∈ range (D+1),
          (((U ρ i).filter (fun T => T.card = k+j)).card : ℝ) * (3/(n:ℝ))^(k+j) :=
        sum_congr rfl fun ρ hρ => hsplit ρ hρ i hi
      _ = ∑ j ∈ range (D+1), ∑ ρ ∈ Ω,
          (((U ρ i).filter (fun T => T.card = k+j)).card : ℝ) * (3/(n:ℝ))^(k+j) := sum_comm
      _ ≤ ∑ j ∈ range (D+1), L * c (k+j) := sum_le_sum fun j _ => hslice i hi (k+j)
      _ = _ := by rw [mul_sum]
  have hbi : ∀ ρ, weightSum (I.biUnion (U ρ)) ≤ ∑ i ∈ I, weightSum (U ρ i) :=
    fun ρ => weight_biUnion_any I (U ρ)
  set s := ∑ j ∈ range (D+1), c (k+j)
  have av : (∑ ρ ∈ Ω, weightSum (I.biUnion (U ρ))) ≤ ∑ _ ∈ Ω, (1:ℝ)/100 := by
    calc
      _ ≤ ∑ ρ ∈ Ω, ∑ i ∈ I, weightSum (U ρ i) := sum_le_sum fun ρ _ => hbi ρ
      _ = ∑ i ∈ I, ∑ ρ ∈ Ω, weightSum (U ρ i) := sum_comm
      _ ≤ ∑ _ ∈ I, L * s := sum_le_sum one
      _ = L * (I.card * s) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ L * (1/200) := mul_le_mul_of_nonneg_left hsum hL0
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [hL]
  obtain ⟨ρ, hρ, hc⟩ := exists_le_of_sum_le hΩ av
  exact ⟨ρ, hρ, hc⟩

/-- **The count of `DeferredActivation`, given the code.**  If on average every family has at
most `L·Q·(j+1)^3·2·(1/5)^j` weighted supports of size `j` (the shape `word_weight` gives,
`Q` the polynomial factor and `(j+1)^3` the compositions), and `|I|·Q·640·(1/4)^k ≤ 1/200`,
one restriction carries total weight `≤ 1/100` for all families. -/
theorem choose_deferred (Ω : Finset γ) (hΩ : Ω.Nonempty) (I : Finset ι)
    (U : γ → ι → Finset (Finset (E m n))) (k D : ℕ)
    (hsz : ∀ ρ ∈ Ω, ∀ i ∈ I, ∀ T ∈ U ρ i, k ≤ T.card ∧ T.card ≤ k + D)
    (L Q : ℝ) (hL : L ≤ 2 * Ω.card) (hL0 : 0 ≤ L) (hQ : 0 ≤ Q)
    (hslice : ∀ i ∈ I, ∀ j, (∑ ρ ∈ Ω, (((U ρ i).filter (fun T => T.card = j)).card : ℝ) *
      (3/(n:ℝ))^j) ≤ L * (Q * (((j:ℝ)+1)^3 * (2 * (1/5)^j))))
    (hsmall : (I.card : ℝ) * (Q * (640 * (1/4)^k)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum (I.biUnion (U ρ)) ≤ 1/100 := by
  refine choose_low Ω hΩ I U k D hsz _ L hL hL0 hslice ?_
  refine le_trans ?_ hsmall
  gcongr
  calc (∑ i ∈ range (D+1), Q * ((((k+i:ℕ):ℝ)+1)^3 * (2 * (1/5)^(k+i))))
      = Q * (2 * ∑ i ∈ range (D+1), (((k+i:ℕ):ℝ)+1)^3 * (1/5)^(k+i)) := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ Q * (2 * (320 * (1/4)^k)) := by gcongr; exact series_cube k D
    _ = _ := by ring

/-! ### Transcripts with prefix-dependent ranges -/


/-- **Prefix-coded transcripts** (the note's "pathwise product" step): a set of transcripts of
length `L` in which, after any prefix of length `i`, at most `r i` symbols occur at position `i`,
has at most `∏ r i` elements.  The ranges may depend on the prefix. -/
theorem card_le_prod_of_prefix {α : Type} [DecidableEq α] :
    ∀ (L : ℕ) (r : ℕ → ℕ) (S : Finset (List α)), (∀ w ∈ S, w.length = L) →
    (∀ i (u : List α), ((S.filter (fun w => u <+: w ∧ u.length = i)).image
        (fun w => w[i]?)).card ≤ r i) →
    S.card ≤ ∏ i ∈ range L, r i := by
  intro L
  induction L with
  | zero =>
    intro r S hlen _
    simp only [range_zero, prod_empty]
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [List.length_eq_zero_iff.mp (hlen a ha), List.length_eq_zero_iff.mp (hlen b hb)]
  | succ L ih =>
    intro r S hlen hr
    let H := S.image (fun w => w[0]?)
    let T : Option α → Finset (List α) := fun x => (S.filter (fun w => w[0]? = x)).image List.tail
    have hH : H.card ≤ r 0 := by
      have := hr 0 []
      simpa [H, List.nil_prefix] using this
    have hT : ∀ x ∈ H, (T x).card ≤ ∏ i ∈ range L, r (i+1) := by
      intro x _
      refine ih (fun i => r (i+1)) (T x) ?_ ?_
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := mem_image.mp hw
        rw [List.length_tail, hlen w' (mem_filter.mp hw').1]; rfl
      · intro i u
        rcases x with _ | a
        · -- all lists of `S` have length `L+1 ≥ 1`, so no head is `none`
          have : S.filter (fun w => w[0]? = none) = ∅ := by
            refine filter_eq_empty_iff.mpr fun w hw h => ?_
            have hl := hlen w hw
            rw [List.getElem?_eq_none_iff] at h
            omega
          simp only [T]
          rw [this]
          simp
        · refine le_trans (card_le_card ?_) (hr (i+1) (a :: u))
          intro y hy
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
          obtain ⟨hw1, hpre, hlu⟩ := mem_filter.mp hw
          obtain ⟨w', hw', rfl⟩ := mem_image.mp hw1
          obtain ⟨hS, hh⟩ := mem_filter.mp hw'
          refine mem_image.mpr ⟨w', mem_filter.mpr ⟨hS, ?_, by simp [hlu]⟩, ?_⟩
          · cases w' with
            | nil => simp at hh
            | cons b v =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hh
              subst hh
              simpa using hpre
          · cases w' with
            | nil => simp at hh
            | cons b v => simp
    have hS : S = H.biUnion (fun x => (S.filter (fun w => w[0]? = x))) := by
      ext w
      simp only [H, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun h => ⟨w[0]?, ⟨w, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    calc S.card ≤ ∑ x ∈ H, (S.filter (fun w => w[0]? = x)).card := by
          conv_lhs => rw [hS]
          exact card_biUnion_le
      _ ≤ ∑ x ∈ H, (T x).card := by
          refine sum_le_sum fun x _ => le_of_eq ?_
          refine (card_image_of_injOn ?_).symm
          intro w hw w' hw' he
          have h1 := (mem_filter.mp hw).2
          have h2 := (mem_filter.mp hw').2
          cases w with
          | nil => have := hlen _ (mem_filter.mp hw).1; simp at this
          | cons b v =>
            cases w' with
            | nil => have := hlen _ (mem_filter.mp hw').1; simp at this
            | cons b' v' =>
              simp only [List.getElem?_cons_zero] at h1 h2
              simp only [List.tail_cons] at he
              rw [← h2] at h1
              simp only [Option.some.injEq] at h1
              rw [h1, he]
      _ ≤ ∑ _x ∈ H, ∏ i ∈ range L, r (i+1) := sum_le_sum hT
      _ = H.card * ∏ i ∈ range L, r (i+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ r 0 * ∏ i ∈ range L, r (i+1) := Nat.mul_le_mul_right _ hH
      _ = ∏ i ∈ range (L+1), r i := by rw [prod_range_succ']; ring

end TheoremP.Mobius.Deferred
