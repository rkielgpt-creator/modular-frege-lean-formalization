module

public import TheoremP.D9Count
public import TheoremP.SwitchMatching

@[expose] public section

/-!
# Item 2 of the unrestricted `6d−9` port: the code and the decoder

Port list: `audits/unrestricted-6d9-audit-2.md` §3, item 2.  Hand source: the sections
"Supports and weighted encoding", "Decoder" and "Count" of the write-up team's
`MixedSwitching.md` (read in `audits/base-ratio-read.md`, PR 746).  The numeric and averaging
steps are in `D9Count.lean`.

## Sub-lemmas (status; a seat taking one says so on 502 first)

* **D2 `count_of_code`** (done): an injective code `(ρ, T, fictitious choices) ↦ (ρ′, word)`
  with `ρ′` in the matching layer `m − n + α(word)` and at least `F^{a}` fictitious choices
  per pair gives `|pairs| ≤ |layer (m−n)|·Σ_words A^{α}·(1/F)^{a}` (`A ≥ 4n²/M`).  This is the
  passage from the decoder to the slice count of `choose_deferred`.
* **D1** (set part done, `union_matching`; tree part open): `ρ′ = ρ ∪ commitments ∪
  fictitious edges` is a matching (audit part 1 §1, item 1).  Open: that the tree's
  commitments and partners have fresh endpoints.
* **D3** (set part done, `dense_pass`, `diffuse_pass`; tree part open): the true candidate
  passes both tests of the two-matching decoder (item 2).  Open: the tree supplies the
  hypotheses (every covering edge of `ρ ∪ E` is in `D`; every diffuse piece avoids `C(J)`).
* **D4** (core done, `spurious_mark`, `DenseTest.mono`; tree part open): a wrong earlier
  candidate uses an unidentified fictitious edge at a dense vertex and can be marked (item 3).
  Open: no block index for a mark (item 4).
* **D5** (open): partners and residual lists: the actual partner is `ρ′`-free and residual
  edges lie in the stage's list of size `≤ cn` (item 5); exceptional queries (item 6).
* **D6** (open): the decoder recovers `(ρ, T)` and the fictitious choices: injectivity of the
  code, from D1–D5.  D3–D6 need the tree with cut nodes (`D9Trunc`, companion-reader seat).

## The conditional form

`decoder_skeleton` is item 2 with the decoder as hypotheses, collected in `DecoderCode`:
**H-fict** (at least `(n/3)^a` fictitious choices), **H-inj** (the decoder recovers
`(ρ, T)` and the choices: D6), **H-layer** (`ρ′` is a matching with `a + b₀` more edges, and
the word records `a`: D1), **H-words** (the words weigh at most
`Q·(j+1)^3·2·(1/5)^j` after `(3/n)^j`: metadata count plus `word_weight`).  From them it
returns one restriction with `weightSum ≤ 1/100` for all families (Bridge (1)).

Written by the constant seat (thread "Shrink the constant in the formal bound", account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Switch.DNF Graded.Tail

variable {m n b : ℕ}

/-- **D2: from an injective code to the count.** -/
theorem count_of_code {γ δ W : Type} (Z : Finset γ) (fict : γ → Finset δ) (a : γ → ℕ)
    {F : ℝ} (hF0 : 0 < F) (hF : ∀ x ∈ Z, F^(a x) ≤ (fict x).card)
    (words : Finset W) (wa α : W → ℕ)
    (enc : (Σ _ : γ, δ) → Finset (E (m+b) m) × W)
    (hinj : Set.InjOn enc ↑(Z.sigma fict))
    (hw : ∀ y ∈ Z.sigma fict, (enc y).2 ∈ words ∧ a y.1 = wa (enc y).2 ∧
      (enc y).1 ∈ layer (m+b) m (m-n+α (enc y).2))
    (hb : b ≤ n) (hn : 2*n ≤ m) {A : ℝ} (ha : 0 ≤ A) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A) :
    (Z.card : ℝ) ≤ (layer (m+b) m (m-n)).card *
      ∑ w ∈ words, A^(α w) * (1/F)^(wa w) := by
  have hF1 : 0 ≤ 1/F := by positivity
  -- each pair is worth its fictitious choices times `(1/F)^a`
  have h1 : (Z.card : ℝ) ≤ ∑ x ∈ Z, ((fict x).card : ℝ) * (1/F)^(a x) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun x hx => ?_
    have := hF x hx
    rw [one_div_pow, ← div_eq_mul_one_div, Nat.cast_one]
    exact (one_le_div (by positivity)).mpr this
  have h2 : ∑ x ∈ Z, ((fict x).card : ℝ) * (1/F)^(a x) =
      ∑ y ∈ Z.sigma fict, (1/F)^(wa (enc y).2) := by
    rw [sum_sigma]
    refine sum_congr rfl fun x hx => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun d hd => ?_
    rw [(hw ⟨x, d⟩ (mem_sigma.mpr ⟨hx, hd⟩)).2.1]
  -- the codes, as a sigma set over the words
  let tgt := words.sigma (fun w => layer (m+b) m (m-n+α w))
  let enc' : (Σ _ : γ, δ) → (Σ _ : W, Finset (E (m+b) m)) := fun y => ⟨(enc y).2, (enc y).1⟩
  have hinj' : Set.InjOn enc' ↑(Z.sigma fict) := by
    intro y hy y' hy' he
    apply hinj hy hy'
    have h1 : (enc y).2 = (enc y').2 := congrArg Sigma.fst he
    have h2 : (enc y).1 = (enc y').1 := by
      have := he
      simp only [enc', Sigma.mk.injEq] at this
      exact eq_of_heq this.2
    exact Prod.ext h2 h1
  have hsub : (Z.sigma fict).image enc' ⊆ tgt := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨h1, -, h3⟩ := hw y hy
    exact mem_sigma.mpr ⟨h1, h3⟩
  have h3 : ∑ y ∈ Z.sigma fict, (1/F)^(wa (enc y).2) ≤ ∑ z ∈ tgt, (1/F)^(wa z.1) := by
    have e : ∑ y ∈ Z.sigma fict, (1/F)^(wa (enc y).2) =
        ∑ z ∈ (Z.sigma fict).image enc', (1/F)^(wa z.1) := by
      rw [sum_image hinj']
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h4 : ∑ z ∈ tgt, (1/F)^(wa z.1) =
      ∑ w ∈ words, ((layer (m+b) m (m-n+α w)).card : ℝ) * (1/F)^(wa w) := by
    rw [sum_sigma]
    refine sum_congr rfl fun w _ => ?_
    simp only [sum_const, nsmul_eq_mul]
  have h5 : ∑ w ∈ words, ((layer (m+b) m (m-n+α w)).card : ℝ) * (1/F)^(wa w) ≤
      ∑ w ∈ words, ((layer (m+b) m (m-n)).card * A^(α w)) * (1/F)^(wa w) :=
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (layer_rate hb hn ha hA (α w))
      (by positivity)
  calc (Z.card : ℝ) ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ _ := h5
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring

/-! ### The decoder's tests, at the level of matchings -/

section Tests
variable {a c : ℕ}

/-- **D1 (set part).**  A matching extended by a matching whose endpoints are free in it is a
matching: `ρ′ = ρ ∪ commitments ∪ fictitious edges` once those have pairwise fresh
endpoints. -/
lemma union_matching {X Y : Finset (E a c)} (hX : IsMatching X) (hY : IsMatching Y)
    (hfree : ∀ y ∈ Y, Free X (.inl y.1) ∧ Free X (.inr y.2)) : IsMatching (X ∪ Y) := by
  intro e he f hf
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
  · exact hX e he f hf
  · have h := hfree f hf
    constructor
    · intro h1; exact absurd h1 (h.1 e he)
    · intro h2; exact absurd h2 (h.2 e he)
  · have h := hfree e he
    constructor
    · intro h1; exact absurd h1.symm (h.1 f hf)
    · intro h2; exact absurd h2.symm (h.2 f hf)
  · exact hY e he f hf

/-- `w` is covered in `M` by an edge outside the forbidden set `J`. -/
def CoveredAllowed (J M : Finset (E a c)) (w : Vtx a c) : Prop := ∃ e ∈ M, At w e ∧ e ∉ J

/-- The dense test of the decoder: every dense vertex of the term is covered by an allowed
edge. -/
def DenseTest (J H M : Finset (E a c)) : Prop := ∀ w : Vtx a c,
  (∃ e ∈ H, At w e) → CoveredAllowed J M w

/-- The diffuse test: the diffuse part is avoided. -/
def DiffuseTest (C M : Finset (E a c)) : Prop := Disjoint C M

/-- **Coverage is monotone** under extension (MixedSwitching, "Decoder", the step used for D4:
removing edges can never create a covered-and-allowed vertex). -/
lemma DenseTest.mono {J H M M' : Finset (E a c)} (h : DenseTest J H M) (hM : M ⊆ M') :
    DenseTest J H M' := fun w hw => by
  obtain ⟨e, he, h1, h2⟩ := h w hw
  exact ⟨e, hM he, h1, h2⟩

/-- **D3 (dense side).**  The true candidate passes the dense test of the decoder when every
edge of `ρ ∪ E` at a dense vertex is in the decoder's dense matching `D`. -/
lemma dense_pass {J H M D : Finset (E a c)} (h : DenseTest J H M)
    (hD : ∀ e ∈ M, (∃ w : Vtx a c, (∃ f ∈ H, At w f) ∧ At w e) → e ∈ D) :
    DenseTest J H D := fun w hw => by
  obtain ⟨e, he, h1, h2⟩ := h w hw
  exact ⟨e, hD e he ⟨w, hw, h1⟩, h1, h2⟩

/-- **D3 (diffuse side).**  The true candidate passes the diffuse test when each piece of the
decoder's diffuse matching avoids its diffuse part. -/
lemma diffuse_pass {C : Finset (E a c)} {ι : Type} (I : Finset ι) (piece : ι → Finset (E a c))
    (h : ∀ i ∈ I, Disjoint C (piece i)) : DiffuseTest C (I.biUnion piece) :=
  (Finset.disjoint_biUnion_right C I piece).mpr h

/-- **D4 (core).**  A term that passes the dense test on `D` but fails it on the real matching
`M`, where `D` minus the fictitious edges `Fi` lies in `M`, has a dense vertex whose only
allowed cover in `D` is fictitious: the decoder can mark that fictitious edge. -/
lemma spurious_mark {J H M D Fi : Finset (E a c)} (hD : DenseTest J H D)
    (hM : ¬ DenseTest J H M) (hsub : D \ Fi ⊆ M) :
    ∃ w : Vtx a c, (∃ f ∈ H, At w f) ∧ ¬ CoveredAllowed J M w ∧
      ∃ e ∈ D, e ∈ Fi ∧ At w e ∧ e ∉ J := by
  simp only [DenseTest, not_forall] at hM
  obtain ⟨w, hw, hn⟩ := hM
  obtain ⟨e, he, h1, h2⟩ := hD w hw
  refine ⟨w, hw, hn, e, he, ?_, h1, h2⟩
  by_contra hf
  exact hn ⟨e, hsub (mem_sdiff.mpr ⟨he, hf⟩), h1, h2⟩

/-! The same tests in the form of `Stage.Term` (`D9Stage.lean`: dense vertices `H`, allowed
edges `A w` at each, diffuse part `C`), so the tree-level decoder can use them directly:
`DenseOK H A M` is the first bullet of `Stage.Eligible` with `M` in place of the seed. -/

/-- Every dense vertex is covered in `M` by an allowed edge. -/
def DenseOK (H : Finset (Vtx a c)) (A : Vtx a c → Finset (E a c)) (M : Finset (E a c)) :
    Prop := ∀ w ∈ H, ∃ e ∈ M, At w e ∧ e ∈ A w

lemma DenseOK.mono {H : Finset (Vtx a c)} {A : Vtx a c → Finset (E a c)} {M M' : Finset (E a c)}
    (h : DenseOK H A M) (hM : M ⊆ M') : DenseOK H A M' := fun w hw => by
  obtain ⟨e, he, h1, h2⟩ := h w hw
  exact ⟨e, hM he, h1, h2⟩

/-- **D3 (dense side), `Term` form.** -/
lemma denseOK_pass {H : Finset (Vtx a c)} {A : Vtx a c → Finset (E a c)} {M D : Finset (E a c)}
    (h : DenseOK H A M) (hD : ∀ e ∈ M, (∃ w ∈ H, At w e ∧ e ∈ A w) → e ∈ D) :
    DenseOK H A D := fun w hw => by
  obtain ⟨e, he, h1, h2⟩ := h w hw
  exact ⟨e, hD e he ⟨w, hw, h1, h2⟩, h1, h2⟩

/-- **D4 (core), `Term` form.**  Passing on `D` and failing on `M ⊇ D \ Fi` leaves a dense
vertex whose allowed cover in `D` is fictitious. -/
lemma spurious_markOK {H : Finset (Vtx a c)} {A : Vtx a c → Finset (E a c)}
    {M D Fi : Finset (E a c)} (hD : DenseOK H A D) (hM : ¬ DenseOK H A M)
    (hsub : D \ Fi ⊆ M) :
    ∃ w ∈ H, (¬ ∃ e ∈ M, At w e ∧ e ∈ A w) ∧ ∃ e ∈ D, e ∈ Fi ∧ At w e ∧ e ∈ A w := by
  simp only [DenseOK, not_forall] at hM
  obtain ⟨w, hw, hn⟩ := hM
  obtain ⟨e, he, h1, h2⟩ := hD w hw
  refine ⟨w, hw, hn, e, he, ?_, h1, h2⟩
  by_contra hf
  exact hn ⟨e, hsub (mem_sdiff.mpr ⟨he, hf⟩), h1, h2⟩

end Tests

/-! ### The conditional skeleton of item 2 -/

/-- The decoder's output for one family and one support size: an injective code of the
pairs `(ρ, T)` with their fictitious choices into (`ρ′` in a matching layer, word), and the
weight of the words.  These are the named hypotheses that the tree-level decoder (D1, D3–D6)
and the metadata count (`card_le_prod_of_prefix`, `word_weight`) must supply. -/
structure DecoderCode (m n b : ℕ) {γ : Type} (Ω : Finset γ)
    (S : γ → Finset (Finset (E (n+b) n))) (F A Qd : ℝ) (j : ℕ) where
  /-- fictitious choices -/
  δ : Type
  fict : (Σ _ : γ, Finset (E (n+b) n)) → Finset δ
  /-- number of fictitious edges -/
  a : (Σ _ : γ, Finset (E (n+b) n)) → ℕ
  /-- **H-fict**: at least `F^a` fictitious choices (MixedSwitching: `F = n/3`) -/
  hfict : ∀ x ∈ Ω.sigma (fun ρ => (S ρ).filter (fun T => T.card = j)),
    F^(a x) ≤ (fict x).card
  W : Type
  words : Finset W
  wa : W → ℕ
  α : W → ℕ
  enc : (Σ _ : (Σ _ : γ, Finset (E (n+b) n)), δ) → Finset (E (m+b) m) × W
  /-- **H-inj**: the decoder recovers `(ρ, T)` and the fictitious choices (D6) -/
  hinj : Set.InjOn enc ↑((Ω.sigma (fun ρ => (S ρ).filter (fun T => T.card = j))).sigma fict)
  /-- **H-layer**: `ρ′` is a matching with `α = a + b₀` more edges (D1), and the word records
  `a` -/
  hw : ∀ y ∈ (Ω.sigma (fun ρ => (S ρ).filter (fun T => T.card = j))).sigma fict,
    (enc y).2 ∈ words ∧ a y.1 = wa (enc y).2 ∧ (enc y).1 ∈ layer (m+b) m (m-n+α (enc y).2)
  /-- **H-words**: the weight of the words (metadata count, `word_weight`) -/
  hweight : (∑ w ∈ words, A^(α w) * (1/F)^(wa w)) * (3/(n:ℝ))^j ≤
    Qd * (((j:ℝ)+1)^3 * (2 * (1/5)^j))

/-- **Item 2, conditional.**  Given the decoder's code for every family and every support size
(`DecoderCode`), one restriction of `Ω` carries total weight `≤ 1/100` for the supports of
all families.  `L = |layer (m−n)| ≤ 2|Ω|` as in `choose_support`. -/
theorem decoder_skeleton {γ ι : Type} (Ω : Finset γ) (hΩ : Ω.Nonempty) (I : Finset ι)
    (U : γ → ι → Finset (Finset (E (n+b) n))) (k D : ℕ)
    (hsz : ∀ ρ ∈ Ω, ∀ i ∈ I, ∀ T ∈ U ρ i, k ≤ T.card ∧ T.card ≤ k + D)
    {F A Qd : ℝ} (hF0 : 0 < F) (hQ : 0 ≤ Qd)
    (hb : b ≤ n) (hn : 2*n ≤ m) (ha : 0 ≤ A) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*A)
    (hL : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    (code : ∀ i ∈ I, ∀ j, DecoderCode m n b Ω (fun ρ => U ρ i) F A Qd j)
    (hsmall : (I.card : ℝ) * (Qd * (640 * (1/4)^k)) ≤ 1/200) :
    ∃ ρ ∈ Ω, weightSum (I.biUnion (U ρ)) ≤ 1/100 := by
  refine choose_deferred Ω hΩ I U k D hsz ((layer (m+b) m (m-n)).card : ℝ) Qd hL
    (by positivity) hQ ?_ hsmall
  intro i hi j
  obtain ⟨δ, fict, a, hfict, W, words, wa, α, enc, hinj, hw, hweight⟩ := code i hi j
  have hc := count_of_code (m := m) (n := n) (b := b)
    (γ := Σ _ : γ, Finset (E (n+b) n)) (δ := δ) (W := W)
    (Ω.sigma (fun ρ => (U ρ i).filter (fun T => T.card = j))) fict a hF0 hfict
    words wa α enc hinj hw hb hn ha hA
  have hZ : ((Ω.sigma (fun ρ => (U ρ i).filter (fun T => T.card = j))).card : ℝ) =
      ∑ ρ ∈ Ω, (((U ρ i).filter (fun T => T.card = j)).card : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
  rw [← sum_mul, ← hZ]
  have hl0 : (0:ℝ) ≤ ((layer (m+b) m (m-n)).card : ℝ) := Nat.cast_nonneg _
  have h3 : (0:ℝ) ≤ (3/(n:ℝ))^j := by positivity
  calc _ ≤ (((layer (m+b) m (m-n)).card : ℝ) * ∑ w ∈ words, A^(α w) * (1/F)^(wa w)) *
        (3/(n:ℝ))^j := mul_le_mul_of_nonneg_right hc h3
    _ = ((layer (m+b) m (m-n)).card : ℝ) *
        ((∑ w ∈ words, A^(α w) * (1/F)^(wa w)) * (3/(n:ℝ))^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight hl0

end TheoremP.Mobius.Deferred
