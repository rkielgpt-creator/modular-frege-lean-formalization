module

public import TheoremP.LocalScale
public import TheoremP.D9Join
public import TheoremP.NetDegree
public import TheoremP.GradedBooleanise

@[expose] public section

/-!
# 6d−9 port, item 9: the assembly (conditional)

HELD (H10). Second Lean seat, P vs NP team. Hand source: the last section of `MixedTransfer.md`
("Closing the estimate"), hidden-seed version (`h = k`): `R = t(p−1)`, `k = 2^20·t`,
`μ = k(p−1)`, `a = 40h + 4μ`, `a₀ = R(p−1)`, `L = 2^40(p−1)`.

* `budget`: `3a + 2a₀ ≤ LR`, `(p−1)μ ≤ LR` and `μ + a₀ ≤ LR` at those constants, every prime.
* `JoinLaw.mono`: a join law at budget `Δ` holds at every larger budget.
* `bottom_gate`: the bottom OR gets `1 − Y` from `D9.bottom_factor`, costs `≤ a`.
* `odd_side`: the odd side of a depth-two OR from `D9.prefix_join`, cost `4μ'`.
* `depth_two_gate`: odd side (cost `a`) and ordinary approximation lifted back (cost `2a + 2a₀`,
  a hypothesis: Bridge's ordinary side) fused by `1 − (1 − Y_F)(1 − A)` at cost `3a + 2a₀`.
* `low_of_gates`: `Low G E W S t T Δ 2 (L·R) A` from per-gate data, one local test per gate.
* **`assembly`**: with `depth_two_suffices`, no refutation of the input CNF.

Everything from items 1–6 (tree identities, truncation, union law, Booleanisation, decoder,
sampling, `Y ≡ Dℓ`, the diffuse kill and absorption) enters as named hypotheses at each vector of
the gate's local test; nothing here is about trees.
-/

noncomputable section
namespace TheoremP.Graded.D9Assembly
open RankApprox ModFrege MvPolynomial Module Finset Classical TheoremP.Graded.LocalGate

/-! ## Constants and the budget -/

/-- Cutoff `k = 2^20·t` (= `h` in the hidden-seed version). -/
def kC (t : ℕ) : ℕ := 2^20 * t
/-- `μ = 2k(p−1)`, the degree of `Y_F = g_F^{p−1}`: the port counts degree 2 per edge (`gP` has
degree `≤ 2k`), so the hand text's `k(p−1)` doubles (lead's ruling, 22 Dec 23:22). -/
def muC (p t : ℕ) : ℕ := 2 * kC t * (p - 1)
/-- Cost of each new join.  The hand text's `a = 40h + 4μ` (`h = k`) is raised to
`8k(2p + 13)`, the odd side's cost at the port's parameters (`D9OddGate.odd_gate_params`:
`H = 2k`, `a = 10k`, `L = 16k`, `c = 2k(p + 6)`, budget `4μ′ = 8k(2p + 13)`); lead, 22:36 UTC. -/
def aC (p t : ℕ) : ℕ := 8 * kC t * (2 * p + 13)
/-- Cost of the ordinary approximation, `a₀ = R(p−1)`. -/
def a0C (p t : ℕ) : ℕ := rate p t * (p - 1)
/-- `L = 2^40(p−1)`. -/
def LC (p : ℕ) : ℕ := 2^40 * (p - 1)

/-- **The budget of MixedTransfer**: `3a + 2a₀ ≤ LR`, `(p−1)μ ≤ LR`, `μ + a₀ ≤ LR`. -/
theorem budget {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    3 * aC p t + 2 * a0C p t ≤ LC p * rate p t ∧ (p - 1) * muC p t ≤ LC p * rate p t ∧
      muC p t + a0C p t ≤ LC p * rate p t := by
  unfold aC a0C LC muC kC rate
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [show q + 2 - 1 = q + 1 by omega]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le t, Nat.zero_le q, Nat.zero_le (q * t),
    Nat.zero_le (q * q * t)]

variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V}

/-! ## Gate laws -/

theorem JoinLaw.mono {Δ Δ' : ℕ} {s : Finset ι} {B : ι → Poly p σ} {x : Poly p σ} {v : V}
    (h : JoinLaw E Δ s B x v) (hΔ : Δ ≤ Δ') : JoinLaw E Δ' s B x v :=
  ⟨fun j hj => (h.upper j hj).up (by omega),
    fun r z hz hh => (h.least r z hz hh).up (by omega)⟩

lemma bool_fuse {U A : Poly p σ} (bu : Boolean U) (ba : Boolean A) :
    Boolean (1 - (1 - U) * (1 - A)) := by
  refine bool_neg ?_
  intro x hx
  rw [map_mul]
  rcases bool_neg bu x hx with e | e
  · rw [e, zero_mul]; exact Or.inl rfl
  · rw [e, one_mul]; exact bool_neg ba x hx

/-- **Bottom OR** (item 8 output): `1 − Y` with every cost of `bottom_factor` at most `a`. -/
theorem bottom_gate {I : Finset ι} {u : ι → Poly p σ} {Y D ℓ : Poly p σ} {v : V}
    {aY c kD hD hℓ du a : ℕ} (hY : ZeroAt E v aY (Y - D*ℓ))
    (dD : D.totalDegree ≤ kD) (du' : ∀ j ∈ I, (u j).totalDegree ≤ du)
    (up : ∀ j ∈ I, ZeroAt E v c (D*ℓ*u j))
    (lD : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt E v r (z*u j)) →
      ZeroAt E v (r+hD) (z*D - z))
    (lℓ : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ I, ZeroAt E v r (z*u j)) →
      ZeroAt E v (r+hℓ) (z*ℓ - z))
    (f1 : aY + du ≤ 2*a) (f2 : c ≤ 2*a) (f3 : hD ≤ a) (f4 : kD + hℓ ≤ a) (f5 : aY ≤ a) :
    JoinLaw E a I u (1 - Y) v :=
  D9.bottom_factor (dY := 0) hY dD du' up lD lℓ f1 f2 f3 f4 f5

/-- **Odd side of a depth-two OR** (items 6–7 output, through `prefix_join`): prefixes `Y k`
with differences of degree `≤ μ'`, the upper and selector equations at `4μ'`. -/
theorem odd_side {B : ℕ → Poly p σ} (Y : ℕ → Poly p σ) {m μ' a : ℕ} {v : V} (h0 : Y 0 = 0)
    (deg : ∀ i ∈ Finset.range m, (Y (i+1) - Y i).totalDegree ≤ μ')
    (up : ∀ i ∈ Finset.range m, ZeroAt E v (4*μ') ((1 - Y m) * B i))
    (sel : ∀ i ∈ Finset.range m, ZeroAt E v (4*μ') ((Y (i+1) - Y i) * (1 - B i)))
    (fit : 4*μ' ≤ a) : JoinLaw E a (Finset.range m) B (Y m) v :=
  JoinLaw.mono (D9.prefix_join Y h0 deg up sel) fit

/-- **Depth-two OR**: odd side at cost `a` and the ordinary side lifted back at cost
`2a + 2a₀`, fused at `3a + 2a₀`. -/
theorem depth_two_gate {s₁ u : Finset ι} {B : ι → Poly p σ} {YF A : Poly p σ} {v : V}
    {a a₀ Δ μ : ℕ} (dY : YF.totalDegree ≤ μ) (hμ : μ ≤ a) (dA : A.totalDegree ≤ a₀)
    (hodd : JoinLaw E a s₁ B YF v) (hord : JoinLaw E (2*a + 2*a₀) u B A v)
    (fit : 3*a + 2*a₀ ≤ Δ) :
    JoinLaw E Δ (s₁ ∪ u) B (1 - (1 - YF) * (1 - A)) v :=
  fuse (dY.trans hμ) (dA.trans (by omega)) hodd hord (by omega)

/-- **A join law moves along a `ZeroAt` equality.** If `Y' ≡ Y` at level `c` and the children
have degree `≤ b`, a join law for `Y` at budget `Δ` is one for `Y'` at any `Δ' ≥ Δ, c` with
`c + b ≤ 2Δ'`. Used with `booleanise`: a tree polynomial `g` that is Boolean only up to `ZeroAt`
is replaced by the exactly Boolean `g^(p−1)`. -/
theorem JoinLaw.congr {Δ Δ' c b : ℕ} {s : Finset ι} {B : ι → Poly p σ} {Y Y' : Poly p σ} {v : V}
    (h : JoinLaw E Δ s B Y v) (hY : ZeroAt E v c (Y' - Y))
    (hB : ∀ j ∈ s, (B j).totalDegree ≤ b) (h1 : Δ ≤ Δ') (h2 : c ≤ Δ') (h3 : c + b ≤ 2*Δ') :
    JoinLaw E Δ' s B Y' v := by
  refine ⟨fun j hj => ?_, fun r z hz hk => ?_⟩
  · have e : (1 - Y') * B j = (1 - Y) * B j - (Y' - Y) * B j := by ring
    rw [e]
    exact ((h.upper j hj).up (by omega)).sub (hY.right (hB j hj) h3)
  · have e : z * Y' = z * Y + z * (Y' - Y) := by ring
    rw [e]
    exact ((h.least r z hz hk).up (by omega)).add (hY.left hz (by omega))

/-- **Booleanised join law.** A join law for `g` (Boolean up to level `ℓ`, degree `≤ μ`) gives
one for the exactly Boolean `g^(p−1)` of degree `≤ (p−1)μ`, at budget
`Δ' ≥ Δ, ℓ + (p−2)μ` with `ℓ + (p−2)μ + b ≤ 2Δ'`. -/
theorem JoinLaw.booleanise {Δ Δ' ℓ μ b : ℕ} {s : Finset ι} {B : ι → Poly p σ} {g : Poly p σ}
    {v : V} (hp : 3 ≤ p) (h : JoinLaw E Δ s B g v) (hg : ZeroAt E v ℓ (g * g - g))
    (hd : g.totalDegree ≤ μ) (hB : ∀ j ∈ s, (B j).totalDegree ≤ b) (h1 : Δ ≤ Δ')
    (h2 : ℓ + (p-2)*μ ≤ Δ') (h3 : ℓ + (p-2)*μ + b ≤ 2*Δ') :
    JoinLaw E Δ' s B (g^(p-1)) v ∧ Boolean (g^(p-1)) ∧ (g^(p-1)).totalDegree ≤ (p-1)*μ := by
  refine ⟨JoinLaw.congr h (Graded.booleanise hg hd hp) hB h1 h2 h3, ?_, ?_⟩
  · intro u _
    have h := pow_pred_boolean g u
    rw [map_sub, map_mul, sub_eq_zero] at h
    exact bit_iff.mp h
  · exact (pow_pred_degree g).trans (Nat.mul_le_mul_left _ hd)

/-! ## The ordinary side of a depth-two OR -/

/-- **The ordinary side (Bridge), at cost `2a + 2a₀`.** Let the ordinary children `u` of a
depth-two OR flatten to a family `f` on `w = ⋃_{i ∈ u} q i` of degree `≤ p − 1`, each child
obeying its small join law at budget `b ≤ a` on `S`. Main's `ordinary` (one rank approximation)
gives a Boolean `Ao` of degree `≤ a₀ = R(p−1)` and one local test `C` of the usual cost, and
`flatten` lifts its law on `w` to the law on `u` at budget `2a₀ + 2b ≤ 2a + 2a₀`. -/
theorem ordinary_side [FiniteDimensional (ZMod p) V] {J : Type} {D η H κ t a b : ℕ} {W Z S : Submodule (ZMod p) V}
    (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    {A : ι → Poly p σ} {u : Finset ι} {f : J → Poly p σ} {w : Finset J} {q : ι → Finset J}
    (hw : w = u.biUnion q) (hf : ∀ j ∈ w, (f j).totalDegree ≤ p - 1)
    (hη : p - 1 ≤ η) (ht : 1 ≤ t) (hroom : t*(p-1)*(p-1) + (p-1) + η ≤ D)
    (hsmall : ∀ v ∈ S, ∀ i ∈ u, JoinLaw E b (q i) f (A i) v) (hb : b ≤ a) :
    ∃ (Ao : Poly p σ) (C : Submodule (ZMod p) V),
      Ao.totalDegree ≤ a0C p t ∧ Boolean Ao ∧
      (∀ v ∈ S, v ∈ C → JoinLaw E (2*a + 2*a0C p t) u A Ao v) ∧
      4^t * gap W C ≤ 2*3^t*finrank (ZMod p) W + 4^t*(100*(w.card+1)^3*κ) := by
  obtain ⟨Ao, C, hdeg, hbool, hlaw, hcost⟩ :=
    ordinary (Δ := a0C p t) hc win hη hf ht (by unfold a0C; exact le_rfl) hroom
  have hR : 1 ≤ rate p t := positive ht p
  have hpa : p - 1 ≤ a0C p t := by unfold a0C; exact Nat.le_mul_of_pos_left _ hR
  refine ⟨Ao, C, hdeg, hbool, fun v hv hvC => ?_, hcost⟩
  exact JoinLaw.mono (flatten hw (hsmall v hv) (fun j hj => (hf j hj).trans hpa) hdeg
    (hlaw v hvC)) (by omega)

/-! ## The low table -/

variable {d : ℕ} [FiniteDimensional (ZMod p) V] [Fintype ι]

/-- What a disjunction gate of depth `≤ 2` needs: either a bottom OR with the data of
`bottom_gate` at every vector of one local test, or a depth-two OR with an odd side and an
ordinary side at every such vector. -/
def OrData (E : System p σ V) (W S : Submodule (ZMod p) V) (t T a a₀ μ : ℕ)
    (A : ι → Poly p σ) (s : Finset ι) (x : Poly p σ) : Prop :=
  (∃ Y, x = 1 - Y ∧ Y.totalDegree ≤ μ ∧ Boolean (1 - Y) ∧
    ∃ C, 4^t * gap W C ≤ T ∧ ∀ v ∈ S, v ∈ C → JoinLaw E a s A (1 - Y) v) ∨
  (∃ YF Ao s₁ u, s = s₁ ∪ u ∧ x = 1 - (1 - YF) * (1 - Ao) ∧ YF.totalDegree ≤ μ ∧
    Ao.totalDegree ≤ a₀ ∧ Boolean YF ∧ Boolean Ao ∧
    ∃ C, 4^t * gap W C ≤ T ∧ ∀ v ∈ S, v ∈ C →
      JoinLaw E a s₁ A YF v ∧ JoinLaw E (2*a + 2*a₀) u A Ao v)

omit [FiniteDimensional (ZMod p) V] in
/-- **The low table from per-gate data.** Inputs, constants, negations and MODs of depth
`≤ 2` come with their degree, Booleanity and law (`simple`); disjunctions come with `OrData`.
With `μ ≤ a`, `μ + a₀ ≤ LR`, `3a + 2a₀ ≤ Δ`, this is `Low … Δ 2 (L·R) A`. -/
theorem low_of_gates (G : Net p σ ι d) {W S : Submodule (ZMod p) V} {t T Δ LR a a₀ μ : ℕ}
    (A : ι → Poly p σ) (hμa : μ ≤ a) (hdeg : μ + a₀ ≤ LR) (hΔ : 3*a + 2*a₀ ≤ Δ)
    (simple : ∀ i, G.depth i ≤ 2 → (∀ s, G.atGate i ≠ .dis s) →
      (A i).totalDegree ≤ LR ∧ Boolean (A i) ∧ Law E W S t T Δ A (A i) (G.atGate i))
    (ors : ∀ i s, G.depth i ≤ 2 → G.atGate i = .dis s → OrData E W S t T a a₀ μ A s (A i)) :
    Low G E W S t T Δ 2 LR A := by
  intro i hi
  by_cases hd : ∃ s, G.atGate i = .dis s
  · obtain ⟨s, hs⟩ := hd
    rw [hs]
    rcases ors i s hi hs with ⟨Y, hx, dY, bY, C, hgap, hC⟩ | ⟨YF, Ao, s₁, u, hsu, hx, dY, dA,
      bY, bA, C, hgap, hC⟩
    · rw [hx]
      refine ⟨(D9.deg_one_sub dY).trans (by omega), bY, C, fun v hv hvC => ?_, hgap⟩
      exact JoinLaw.mono (hC v hv hvC) (by omega)
    · rw [hx]
      refine ⟨D9.deg_one_sub (deg_mul (D9.deg_one_sub dY) (D9.deg_one_sub dA)) |>.trans
        (by omega), bool_fuse bY bA, C, fun v hv hvC => ?_, hgap⟩
      obtain ⟨ho, hr⟩ := hC v hv hvC
      rw [hsu]
      exact depth_two_gate dY hμa dA ho hr hΔ
  · push Not at hd
    exact simple i hi hd


/-! ## `simple` from the net's value laws -/

omit [FiniteDimensional (ZMod p) V] [Fintype ι] in
/-- An `OrData` gate value has degree `≤ μ + a₀` and is Boolean. -/
lemma orData_good {E : System p σ V} {W S : Submodule (ZMod p) V} {t T a a₀ μ : ℕ}
    {A : ι → Poly p σ} {s : Finset ι} {x : Poly p σ} (h : OrData E W S t T a a₀ μ A s x) :
    x.totalDegree ≤ μ + a₀ ∧ Boolean x := by
  rcases h with ⟨Y, hx, dY, bY, -⟩ | ⟨YF, Ao, s₁, u, -, hx, dY, dA, bY, bA, -⟩
  · rw [hx]; exact ⟨(D9.deg_one_sub dY).trans (by omega), bY⟩
  · rw [hx]
    exact ⟨D9.deg_one_sub (deg_mul (D9.deg_one_sub dY) (D9.deg_one_sub dA)), bool_fuse bY bA⟩

omit [FiniteDimensional (ZMod p) V] [Fintype ι] in
open TheoremP.Mobius.NetData in
/-- **`simple`, discharged.** If the gate values obey the net's laws (`Values`: inputs are
variables, extras `0`, negations `1 − ·`, MODs `modPoly`), depth-`0` ORs are `0`, ORs of depth
`≤ 1` are Boolean of degree `≤ μ` and ORs of depth `≤ 2` Boolean of degree `≤ LR`, with
`p − 1 ≤ μ` and `(p−1)μ ≤ LR`, then every non-OR gate of depth `≤ 2` has degree `≤ LR`, is
Boolean, and obeys its law (via `NetData.deg_two`). -/
theorem simple_of_values (G : Net p σ ι d) {E : System p σ V} {W S : Submodule (ZMod p) V}
    {t T Δ μ LR : ℕ} (A : ι → Poly p σ) (v : Values G A A)
    (h0 : ∀ i s, G.depth i = 0 → G.atGate i = .dis s → A i = 0)
    (hd : ∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → Good (A i) μ)
    (ht : ∀ i s, G.depth i ≤ 2 → G.atGate i = .dis s → Good (A i) LR)
    (hr : p - 1 ≤ μ) (hm : (p - 1) * μ ≤ LR) :
    ∀ i, G.depth i ≤ 2 → (∀ s, G.atGate i ≠ .dis s) →
      (A i).totalDegree ≤ LR ∧ Boolean (A i) ∧ Law E W S t T Δ A (A i) (G.atGate i) := by
  classical
  let D : ι → Poly p σ := fun i => if (∃ s, G.atGate i = .dis s) ∧ G.depth i ≠ 0 then A i else 0
  have good0 : ∀ r, Good (0 : Poly p σ) r := fun r => ⟨by simp, by simp [Boolean]⟩
  have v' : Values G D A :=
    { input := v.input, extra := v.extra, neg := v.neg, md := v.md
      dis := by
        intro i s h
        by_cases h1 : G.depth i = 0
        · simp only [D, h1, ne_eq, not_true_eq_false, and_false, ite_false]; exact h0 i s h1 h
        · simp only [D]; split_ifs with hh
          · rfl
          · exact absurd ⟨⟨s, h⟩, h1⟩ hh }
  have h0' : ∀ i, G.depth i = 0 → D i = 0 := by
    intro i hi; simp [D, hi]
  have hd' : ∀ i, G.depth i ≤ 1 → Good (D i) μ := by
    intro i hi
    simp only [D]; split_ifs with h
    · obtain ⟨⟨s, e⟩, -⟩ := h; exact hd i s hi e
    · exact good0 μ
  have ht' : ∀ i, G.depth i ≤ 2 → Good (D i) LR := by
    intro i hi
    simp only [D]; split_ifs with h
    · obtain ⟨⟨s, e⟩, -⟩ := h; exact ht i s hi e
    · exact good0 LR
  intro i hi hnd
  obtain ⟨hdeg, hb⟩ := deg_two v' h0' hd' ht' hr hm i hi
  refine ⟨hdeg, hb, ?_⟩
  cases h : G.atGate i with
  | input y => exact v.input h
  | extra j => exact v.extra h
  | neg j => exact v.neg h
  | md a s => exact v.md h
  | dis s => exact absurd h (hnd s)

/-! ## The conditional theorem -/

variable {r t L η Δ H κ : ℕ} {W Z S : Submodule (ZMod p) V}

/-- **Assembly of the unrestricted 6d−9 port (item 9), conditional.** At the constants of
MixedTransfer (`L = 2^40(p−1)`, `a = 40k + 4μ`, `a₀ = R(p−1)`, `k = 2^20·t`), per-gate data for
the gates of depth `≤ 2` (`simple` for literals, constants, negations and MODs of degree
`≤ (p−1)μ ≤ LR`; `OrData` for bottom and depth-two ORs, one local test per gate) and the
hypotheses of `depth_two_suffices` give: the net refutes no CNF with a good input. -/
theorem assembly (G : Net p σ ι d)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = LC p)
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (hc : Control E (16*Δ) η H κ) (win : GoodWindow E (16*Δ) η H W Z)
    (hκ : 100000*(2^r+1)^6*κ ≤ H)
    (htail : 100*gap W S ≤ H)
    (A : ι → Poly p σ)
    (simple : ∀ i, G.depth i ≤ 2 → (∀ s, G.atGate i ≠ .dis s) →
      (A i).totalDegree ≤ L * rate p t ∧ Boolean (A i) ∧
        Law E W S t (limitCost r (finrank (ZMod p) W) κ) Δ A (A i) (G.atGate i))
    (ors : ∀ i s, G.depth i ≤ 2 → G.atGate i = .dis s →
      OrData E W S t (limitCost r (finrank (ZMod p) W) κ) (aC p t) (a0C p t) (muC p t) A s (A i))
    {F : CNF σ} (inp : E.Input F) : ¬ Refutation G F := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨b1, -, b3⟩ := budget hp t
  have hL1 : 1 ≤ L := by rw [hL]; unfold LC; exact Nat.mul_pos (by norm_num) (by omega)
  have hR : 1 ≤ rate p t := positive (by omega) p
  have hLRΔ : L * rate p t ≤ Δ := by
    rw [hΔ]
    exact Nat.mul_le_mul_left L (by
      calc rate p t = (rate p t)^1 := (pow_one _).symm
        _ ≤ (rate p t)^(d-1) := Nat.pow_le_pow_right hR (by omega))
  have hμa : muC p t ≤ aC p t := by
    unfold aC muC
    have : 2 * (p - 1) ≤ 8 * (2 * p + 13) := by omega
    calc 2 * kC t * (p - 1) = kC t * (2 * (p - 1)) := by ring
      _ ≤ kC t * (8 * (2 * p + 13)) := Nat.mul_le_mul_left _ this
      _ = 8 * kC t * (2 * p + 13) := by ring
  rw [← hL] at b1 b3
  refine depth_two_suffices G hd hL1 ht hη hΔ hs hc win hκ htail A ?_ inp
  exact low_of_gates G A hμa b3 (b1.trans hLRΔ) simple ors

open TheoremP.Mobius.NetData in
/-- **Assembly with `simple` discharged.** As `assembly`, but the per-gate data for literals,
constants, negations and MODs is replaced by the net's value laws (`Values G A A`), plus: ORs of
depth `0` are `0` and ORs of depth `≤ 1` have degree `≤ μ = 2^20·t·(p−1)`. -/
theorem assembly_values (G : Net p σ ι d)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = LC p)
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (hc : Control E (16*Δ) η H κ) (win : GoodWindow E (16*Δ) η H W Z)
    (hκ : 100000*(2^r+1)^6*κ ≤ H)
    (htail : 100*gap W S ≤ H)
    (A : ι → Poly p σ) (v : Values G A A)
    (h0 : ∀ i s, G.depth i = 0 → G.atGate i = .dis s → A i = 0)
    (hbot : ∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (A i).totalDegree ≤ muC p t)
    (ors : ∀ i s, G.depth i ≤ 2 → G.atGate i = .dis s →
      OrData E W S t (limitCost r (finrank (ZMod p) W) κ) (aC p t) (a0C p t) (muC p t) A s (A i))
    {F : CNF σ} (inp : E.Input F) : ¬ Refutation G F := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨-, b2, b3⟩ := budget hp t
  rw [← hL] at b2 b3
  refine assembly G hd ht hL hη hΔ hs hc win hκ htail A ?_ ors inp
  refine simple_of_values G A v h0 (fun i s hi e => ⟨hbot i s hi e, (orData_good
    (ors i s (by omega) e)).2⟩) (fun i s hi e => Good.up (orData_good (ors i s hi e)) b3)
    ?_ b2
  unfold muC kC
  subst ht
  have : 1 ≤ 2^20 * (6*(r+1)) := Nat.mul_pos (by norm_num) (by omega)
  nlinarith

end TheoremP.Graded.D9Assembly
