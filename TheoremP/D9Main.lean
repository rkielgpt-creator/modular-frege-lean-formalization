module

public import TheoremP.D9H2TopLit
public import TheoremP.D9Assembly
public import TheoremP.D9GoodSample
public import TheoremP.D9H2TopX
public import TheoremP.D9H2Window
public import TheoremP.D9WordsCount
public import TheoremP.D9HinjSplit

@[expose] public section

/-!
# The port's top statement for the unrestricted 6d−9 chain (`d9_main`)

Prior art checked (22 Dec, 23:15 UTC): `D9Assembly.assembly_values` (item 9) takes `OrData` for
every OR gate of depth `≤ 2` as a hypothesis; `D9H2TopLit.h2_top_lit` gives one restriction, one
window and the odd side's law for one list.  Nothing composes them, and nothing builds `OrData`
from the literal odd side (`D9ChildLit`).  This file does both; the other seats' files are
untouched.

* `ors_lit`: `OrData` (at `aC`, `a0C`, `muC`) for a gate given by `GateLit`: a **bottom OR** of
  a term `J = termOf Jset Hs` of one of the lists, with its literals (`bottom_lit_params`), or a
  **depth-two OR** whose odd children are the singleton gates of one list and whose ordinary side
  is Bridge's (`odd_gate_params_lit`, reindexed by `joinLaw_image`).
* `d9_main`: `h2_top_fam` for the `OddFamL` families of every list (one list per depth-two OR,
  `γ` indexes them), with the window at `D = 16Δ`, then `assembly_values`.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate TheoremP.Graded.D9Assembly RankApprox
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- A join law on `range m` with children `A ∘ ch` is one on the image of `ch`. -/
theorem joinLaw_image {ι : Type} {Δ mm : ℕ} {A : ι → Poly p σ} {ch : ℕ → ι}
    {Y : Poly p σ} {v : Alg (ZMod p) m n}
    (h : JoinLaw S Δ (range mm) (fun j => A (ch j)) Y v) :
    JoinLaw S Δ ((range mm).image ch) A Y v :=
  ⟨fun j hj => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hj; exact h.upper i hi,
    fun r z hz hk => h.least r z hz fun i hi => hk (ch i) (mem_image_of_mem _ hi)⟩

lemma bool_pow' (g : Poly p σ) : Boolean (g ^ (p - 1)) := by
  intro u _
  have h := pow_pred_boolean g u
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact bit_iff.mp h

/-- **Per-gate data of a disjunction gate of depth `≤ 2`, literal port.** Either a bottom OR of
the term at position `j` of list `g` (built from its forbidden set, with its literals), or a
depth-two OR whose odd children are the singleton gates of list `g` and whose ordinary side is
given (Bridge's `ordinary_side` form). -/
def GateLit (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ)
    (W T : Submodule (ZMod p) (Alg (ZMod p) m n)) (t Tc k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {γ ι : Type} (Js : γ → List (Term m n)) (A : ι → Poly p σ) (s : Finset ι)
    (y : Poly p σ) : Prop :=
  (∃ g j, ∃ hj : j < (Js g).length, y = 1 - gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1) ∧
    ∃ (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) (Tl : ι → Finset (E m n)),
      (Js g)[j] = termOf Jset Hs ∧ Hs.card < k ∧ (∀ c ∈ s, Literal S x (A c) (Tl c)) ∧
      (∀ c ∈ s, Tl c ⊆ Jset) ∧ (∀ e ∈ Jset, ∃ c ∈ s, e ∈ Tl c)) ∨
  (∃ g, ∃ (s₁ u : Finset ι) (ch : ℕ → ι) (Ao : Poly p σ), s = s₁ ∪ u ∧
    s₁ = (range (Js g).length).image ch ∧
    (∀ j (hj : j < (Js g).length), A (ch j) = gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1)) ∧
    y = 1 - (1 - Yp (p := p) k query sat x (Js g) (Js g).length) * (1 - Ao) ∧
    Ao.totalDegree ≤ a0C p t ∧ Boolean Ao ∧
    ∃ C, 4^t * gap W C ≤ Tc ∧
      ∀ v ∈ T, v ∈ C → JoinLaw S (2 * aC p t + 2 * a0C p t) u A Ao v)

/-- **`OrData` from the literal port's gate data.** -/
theorem ors_lit (hx : EdgeMap S x) (Bd : Board S x) {W T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hT : T ≤ S.A 0) {t Tc k : ℕ} (hk1 : 1 ≤ k) (hkC : k ≤ kC t)
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    {γ ι : Type} {Js : γ → List (Term m n)}
    (hF : ∀ v ∈ T, ∀ g fam, OddFamL (Js g) fam → H2mid S x v k query sat fam (2 * k))
    {A : ι → Poly p σ} {s : Finset ι} {y : Poly p σ}
    (h : GateLit S x W T t Tc k query sat Js A s y) :
    OrData S W T t Tc (aC p t) (a0C p t) (muC p t) A s y := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hμ : (p - 1) * (2 * k) ≤ muC p t := by
    unfold muC
    calc (p - 1) * (2 * k) = 2 * k * (p - 1) := by ring
      _ ≤ 2 * kC t * (p - 1) := Nat.mul_le_mul_right _ (by omega)
  have hodd : 8 * k * (p + 7) ≤ aC p t := by unfold aC; nlinarith
  have hbot : 2 * k * (p + 7) ≤ aC p t := by unfold aC; nlinarith
  rcases h with ⟨g, j, hj, rfl, Jset, Hs, Tl, hJ, hHs, hl, hsub, hcov⟩ |
    ⟨g, s₁, u, ch, Ao, hsu, hs₁, hch, rfl, dA, bA, C, hC, hord⟩
  · left
    have hgW : gap W W = 0 := by unfold gap; rw [inf_idem]; exact Nat.sub_self _
    refine ⟨_, rfl, (pow_degree' _ (gP_degree (p := p) k query sat x _) _).trans hμ,
      bool_neg (bool_pow' _), W, by rw [hgW]; simp, fun v hv _ => ?_⟩
    obtain ⟨hA, hedges, hcover, hcoverC⟩ := termOf_lits (I := s) (T := Tl) Jset Hs hsub hcov
    rw [← hJ] at hA hedges hcover hcoverC
    have hJH : ((Js g)[j]).H.card < k := by rw [hJ]; exact hHs
    exact JoinLaw.mono (bottom_lit_params hx Bd (hT hv) k _ hJH hA query sat hsat hquery
      (hF v hv g _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))
      (hF v hv g _ (Or.inr ⟨j, hj, rfl⟩)) hl hedges hcover hcoverC) hbot
  · right
    refine ⟨_, Ao, s₁, u, hsu, rfl, (Yp_degree k query sat x _ _).trans hμ, dA, ?_, bA, C, hC,
      fun v hv hvC => ⟨?_, hord v hv hvC⟩⟩
    · unfold Yp; split_ifs
      · intro u _; simp
      · exact bool_pow' _
    · rw [hs₁]
      exact joinLaw_image (JoinLaw.mono (odd_gate_params_lit hx Bd (hT hv) k hk1 query sat (Js g)
        (fun j => A (ch j)) hch hsat hquery (hF v hv g)) hodd)

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Leaves
open Finset Matching Stage

variable {m n : ℕ}

/-- The singleton-based `OddFamL` families of kind `q` at position `j`. -/
def oddKind (Js : List (Term m n)) (q j : ℕ) : List (Term m n) :=
  if q = 0 then [Js.getD j termNil] else if q = 1 then Js.take j ++ [Js.getD j termNil]
  else if q = 2 then Js ++ [Js.getD j termNil] else if q = 3 then [diffTerm (Js.getD j termNil)]
  else []

/-- **The `OddFamL` families in `5N + 2` slots** (lists of length `≤ N`): slot `a ≤ N` is the
prefix of length `a`; slot `N + 1 + (j + N·q)` is the family of kind `q < 4` at position `j < N`. -/
def oddFN (N : ℕ) (Js : List (Term m n)) (a : ℕ) : List (Term m n) :=
  if a ≤ N then Js.take a else oddKind Js ((a - (N + 1)) / N) ((a - (N + 1)) % N)

lemma oddFN_kind {N : ℕ} (Js : List (Term m n)) {q j : ℕ} (hj : j < N) :
    oddFN N Js (N + 1 + (j + N * q)) = oddKind Js q j := by
  have hN : 0 < N := by omega
  unfold oddFN
  rw [if_neg (by omega), show N + 1 + (j + N * q) - (N + 1) = j + N * q by omega,
    Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hj, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj]

/-- **`hlink` for `h2_top_window`**: every `OddFamL` family of a list of length `≤ N` is in one of
the `5N + 2` slots. -/
theorem oddFN_link {Js : List (Term m n)} {N : ℕ} (hN : Js.length ≤ N) (fam : List (Term m n))
    (h : OddFamL Js fam) : ∃ a < 5 * N + 2, oddFN N Js a = fam := by
  have hg : ∀ i (hi : i < Js.length), Js.getD i termNil = Js[i] := fun i hi =>
    List.getD_eq_getElem _ _ hi
  have slot : ∀ q i, q < 4 → i < Js.length → N + 1 + (i + N * q) < 5 * N + 2 := fun q i hq hi => by
    have : N * q ≤ N * 3 := Nat.mul_le_mul_left _ (by omega)
    omega
  have pre : ∀ i, oddFN N Js i = Js.take i ∨ N < i := fun i => by
    unfold oddFN; split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  rcases h with (h0 | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ⟨Js.length, by omega, by unfold oddFN; rw [if_pos hN, List.take_length, h0]⟩
  · by_cases hiN : i ≤ N
    · exact ⟨i, by omega, by unfold oddFN; rw [if_pos hiN]⟩
    · exact ⟨Js.length, by omega, by
        unfold oddFN; rw [if_pos hN, List.take_length,
          List.take_of_length_le (show Js.length ≤ i by omega)]⟩
  · exact ⟨_, slot 0 i (by omega) hi, by rw [oddFN_kind Js (by omega), oddKind, hg i hi]; simp⟩
  · exact ⟨_, slot 1 i (by omega) hi, by rw [oddFN_kind Js (by omega), oddKind, hg i hi]; simp⟩
  · exact ⟨_, slot 2 i (by omega) hi, by rw [oddFN_kind Js (by omega), oddKind, hg i hi]; simp⟩
  · exact ⟨_, slot 3 i (by omega) hi, by rw [oddFN_kind Js (by omega), oddKind, hg i hi]; simp⟩

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate

variable {m n b : ℕ}

/-- The families of `d9_main`: for gate `g` and slot `i`, `oddFN 2^r (Js g ρ) i`. -/
def FD {γ : Type} (r : ℕ) (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n)) :
    γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n) :=
  fun gi ρ => Leaves.oddFN (2^r) (Js gi.1 ρ) gi.2

/-- The rest tags of `d9_main`: `tagSat` of the witness's log (`D9WordsCount`: 2 on the
saturation answers, 3 else), which meets `hrest` and the tag-2 rule of `hwords_of_potential`. -/
def tagD {γ : Type} (r ks k D : ℕ) (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : γ × Fin (5 * 2^r + 2)) (ρ : Restriction (m+b) m (n+b) n) (T : Finset (E (n+b) n)) :
    E (n+b) n → Fin 4 × Bool :=
  tagSat (supWit ks k D (FD r Js i) query sat ⟨ρ, T⟩).log

set_option maxHeartbeats 4000000 in
/-- **The port's top statement for the whole unrestricted 6d−9 chain.**

`h2_top_window` (constant seat, PR 907: H1, H3 with the extended words, H5, all numerics
discharged at the assembly's window `D = 16Δ`, `η = LC·R^(d−2)`, with `b = p^clog_p(2^30(d+1)Δ)`,
`n = 2(16384·b·η²)²`, `m = K·t·n`, `2^162 ≤ K ≤ 2^230`, `k = 2^20·t`, `t = 6(r+1)`) on the
`OddFamL` families of every list `Js g ρ` (one list per depth-two OR, `|γ| ≤ 2^r`, lengths
`≤ 2^r`; families `FD r Js` in `5·2^r + 2` slots, `hlink` by `oddFN_link`), with the rest tags
`tagSat` (`hrest` by `tagSat_ne_zero`) and `Ω` the sampling good event; then, for every
system on the restricted cube with its edge map and board, every net of depth `d` with at most
`2^r` gates whose disjunctions of depth `1` and `2` are given by `GateLit` data, `ors_lit` and
`assembly_values`: the net refutes no CNF with a good input.  The conclusion also exposes the
window (`Control`, `GoodWindow`), `T ≤ S.A 0` and H2 at `T`, for `D9Net.d9_net`.

Remaining inputs, all named hypotheses (`#print axioms d9_main`: standard axioms only):
* circuit term data from the upstream normal form: `Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU`
  (edges ≤ 4096·t·m, MS l. 7; low degrees ≤ m/(2^50·t), MS l. 19, 23; unions ≤ (2^r+1)^(k+1),
  MS l. 24);
* H3: `bit Wp hwords hinj` (words in `wordsX`; `hinj` = `EdgeBase` + `HSound`);
* saturation at the witness: `hsat`;
* parameters (choices, not open items): `hk hd hη hΔ hb hn hm hK hK' hnm hγ hM hsatL hqueryL`;
* in the conclusion, per net: `Values`, `h0`, `hbot`, `gates` (`GateLit`, which carries the
  ordinary side), `inp` (`Board` comes from the levels, `Board.of_levels`; `D9Net.d9_net`
  discharges `Values`, `h0`, `hbot`, `gates` from the circuit's term data). -/
theorem d9_main (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {γ : Type} [Fintype γ] (hγ : Fintype.card γ ≤ 2^r)
    (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hM : ∀ g ρ, (Js g ρ).length ≤ 2^r)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (FD r Js i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (FD r Js i x.1) (supWit (2*k) k (16*Δ) (FD r Js i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (FD r Js i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x).slots.length
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagD r (2*k) k (16*Δ) Js query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*k) k (16*Δ) Js query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => FD r Js i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (FD r Js i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*k) k (16*Δ) Js query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (FD r Js i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x).slots.length
          (s₀U (FD r Js i) (supWit (2*k) k (16*Δ) (FD r Js i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (Js g ρ) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLit S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => Js g ρ) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, K, h, κ, hkd, hκ, rest⟩ := h2_top_window r p K d hk hd hη hΔ hb hn hm hK hK' hnm
    Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ _ rfl (FD r Js) query sat bit
    (tagD r (2*k) k (16*Δ) Js query sat) (fun i ρ T e => tagSat_ne_zero _ e) Wp hsat
    hwords hinj Js (fun g ρ _ fam hfam => by
      obtain ⟨a, ha, he⟩ := Leaves.oddFN_link (hM g ρ) fam hfam
      exact ⟨⟨a, ha⟩, he⟩)
  refine ⟨ρ, hρ, K, hkd, fun S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨hc, W, Y, T, win, -, t2, t3, hT⟩ := rest S x hx ha hr
  refine ⟨W, T, κ, ⟨Y, h, hc, win⟩, t2, hT, fun G hs Ag v h0 hbot gates Fc inp => ?_⟩
  have hkC : k = kC (6*(r+1)) := hk
  refine assembly_values G hd rfl rfl hη hΔ hs hc win hκ t3 Ag v h0 hbot (fun i s hi e => ?_) inp
  by_cases h0i : G.depth i = 0
  · -- a depth-0 OR has no children and value 0
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have := G.lowerOr e j hj; omega
    rw [h0 i s h0i e, hs0]
    refine Or.inl ⟨1, by ring, by simp, by simp [Boolean], W, ?_, fun v _ _ => ⟨by simp,
      fun r z _ _ => ?_⟩⟩
    · unfold gap; rw [inf_idem]; simp
    · rw [sub_self, mul_zero]; exact TheoremP.Mobius.zeroAt_of_ev (map_zero _)
  · exact Leaves.ors_lit hx Bd t2 (by rw [hkC]; unfold kC; omega) hkC.le (hsatL ρ)
      (hqueryL ρ) hT (gates i s (by omega) hi e)

end TheoremP.Mobius.Stage
