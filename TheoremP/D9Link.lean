module

public import TheoremP.D9PHP
public import TheoremP.D9Agree
public import TheoremP.D9QueryLen

@[expose] public section

/-!
# The H2 families are pulled from fixed full-board lists; a concrete class map

Prior art checked (23 Dec, 00:20 UTC): `Term.pull`, `Alive`, `firstPass_pull` (D9Agree, second
seat) assume a base family `Fb` with `F i ρ = Fb.map (Term.pull ρ)`; nothing on main ties this to
`netLists`/`botTerm` (D9Net).  `D9QueryLen.hqueryL_gated` takes the class link `hrow`/`hcol` for
an arbitrary `cls`; no concrete `cls` is defined anywhere on main (`d9_php` takes `query` as a
hypothesis).  No other seat's file is edited.

## The link (lead's item 1)

* `botTerm_pull`: `botTerm G mk Hb ρ j = Term.pull ρ (termOf ((children G j).biUnion mk) (Hb j))`.
  This is an equality for **every** `ρ`, killed or not (it uses only `Restriction.incident`).
* `netLists_pull`: `netLists n G mk Hb g ρ = (netBase G mk Hb g).map (Term.pull ρ)`, with
  `netBase` a list on the full board that does not depend on `ρ`.
* `oddFN_map`, `FD_pull`: the `5·2^r + 2` H2 families are `Fb i = oddFN (2^r) (netBase …) i`
  mapped by `Term.pull ρ`: `FD r (netLists n G mk Hb) i ρ = (Fb i).map (Term.pull ρ)`.

Lead's ruling (00:15 UTC): `netLists` stays unfiltered and `FD_pull` is the link.  The decoder
scans the full `FbNet i` and indexes by `aliveFamily`, so killed terms do no harm.  No H2mid or
`OddFamL` lemma on main mentions `Alive` (checked by search), so none needs them dropped.

## The class map (lead's item 2)

`clsO Jt θ i` (lead's ruling): the original-degree classes of the original term `Jt i`, on the
original board and independent of `ρ`.  A vertex is in a class only if it is heavy (degree `> θ`)
in `Jt i` (MS l. 19: the classes stop at `δ_min > εM/(2t)`); its class is `Nat.log 2 (m / deg)`.
`clsMS ρ J w := clsO (src ρ J) (ρ.vertex w)` only reads them on `ρ`'s free board.  `clsMS_row`/`clsMS_col` are the class-map
facts in `hqueryL_gated`'s form, and `hqueryL_MS` is `hqueryL` for the class query built on
`clsMS`.  These are not the A3-50 `hrow`/`hcol` on the circuit data.  The heavy test is built
into the class map; that it is the class map of MS (degree buckets) is a reading, trust R.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset Matching Stage Classical

variable {m n a b : ℕ}

lemma pull_termNil (r : Restriction a b m n) : Term.pull r (termNil (m := a) (n := b)) = termNil := by
  simp [Term.pull, termNil, Restriction.heavy, Restriction.residual]

lemma pull_diffTerm (r : Restriction a b m n) (J : Term a b) :
    Term.pull r (diffTerm J) = diffTerm (Term.pull r J) := by
  simp [Term.pull, diffTerm, Restriction.heavy]

lemma getD_map_pull (r : Restriction a b m n) (L : List (Term a b)) (j : ℕ) :
    (L.map (Term.pull r)).getD j termNil = Term.pull r (L.getD j termNil) := by
  rw [← pull_termNil r, List.getD_map]

lemma oddKind_map (r : Restriction a b m n) (L : List (Term a b)) (q j : ℕ) :
    oddKind (L.map (Term.pull r)) q j = (oddKind L q j).map (Term.pull r) := by
  unfold oddKind
  split_ifs <;> simp only [getD_map_pull, List.map_take, List.map_append, List.map_cons,
    List.map_nil, pull_diffTerm]

lemma oddFN_map (r : Restriction a b m n) (N : ℕ) (L : List (Term a b)) (i : ℕ) :
    oddFN N (L.map (Term.pull r)) i = (oddFN N L i).map (Term.pull r) := by
  unfold oddFN
  split_ifs
  · rw [List.map_take]
  · exact oddKind_map r L _ _

/-- `termOf` commutes with restriction, for every `r`. -/
theorem termOf_pull (r : Restriction a b m n) (Jset : Finset (E a b)) (Hs : Finset (Vtx a b)) :
    termOf (r.residual Jset) (r.heavy Hs) = Term.pull r (termOf Jset Hs) := by
  have hA : ∀ w : Vtx m n, edgesAt w \ r.residual Jset = r.residual (edgesAt (r.vertex w) \ Jset) := by
    intro w; ext f
    simp [Restriction.residual, edgesAt, r.incident]
  have hC : (r.residual Jset).filter (fun f => ∀ w ∈ r.heavy Hs, f ∉ edgesAt w) =
      r.residual (Jset.filter fun e => ∀ v ∈ Hs, e ∉ edgesAt v) := by
    ext f
    simp only [Restriction.residual, Restriction.heavy, mem_filter, mem_preimage, edgesAt, mem_univ,
      true_and]
    constructor
    · rintro ⟨hf, hno⟩
      refine ⟨hf, fun v hv hat => ?_⟩
      rcases v with x | y
      · have hx : x = (r.edge f).1 := (show (r.edge f).1 = x from hat).symm
        exact hno (.inl f.1) (by simpa [Restriction.vertex, Restriction.edge, hx] using hv) rfl
      · have hy : y = (r.edge f).2 := (show (r.edge f).2 = y from hat).symm
        exact hno (.inr f.2) (by simpa [Restriction.vertex, Restriction.edge, hy] using hv) rfl
    · rintro ⟨hf, hno⟩
      exact ⟨hf, fun w hw hat => hno _ hw ((r.incident f w).2 hat)⟩
  unfold termOf Term.pull
  congr 1
  · funext w; exact hA w

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

/-- The full-board term of an OR `j` (no restriction). -/
def botBase {p d m b : ℕ} {σ ι : Type} (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (j : ι) : Term (m+b) m :=
  Leaves.termOf ((children G j).biUnion mk) (Hb j)

/-- The full-board odd lists (independent of `ρ`). -/
def netBase {p d m b : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) (g : ι) : List (Term (m+b) m) :=
  if G.depth g = 1 then [botBase G mk Hb g]
  else ((odd G g).sort (· ≤ ·)).map fun c => botBase G mk Hb (base G c)

theorem botTerm_pull {p d m b n : ℕ} {σ ι : Type} (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n) (j : ι) :
    botTerm G mk Hb ρ j = Term.pull ρ (botBase G mk Hb j) :=
  Leaves.termOf_pull ρ _ _

theorem netLists_pull {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) (g : ι) :
    netLists n G mk Hb g ρ = (netBase G mk Hb g).map (Term.pull ρ) := by
  unfold netLists netBase
  split_ifs
  · simp [botTerm_pull]
  · simp [List.map_map, Function.comp_def, botTerm_pull]

/-- The base H2 families on the full board. -/
def FbNet {p d m b : ℕ} {σ ι : Type} [LinearOrder ι] (r : ℕ) (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) (i : ι × Fin (5 * 2^r + 2)) :
    List (Term (m+b) m) :=
  Leaves.oddFN (2^r) (netBase G mk Hb i.1) i.2

/-- **The link**: `F i ρ = Fb i .map (Term.pull ρ)`, for every `ρ`. -/
theorem FD_pull {p d m b n : ℕ} {σ ι : Type} [LinearOrder ι] (r : ℕ) (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) (i : ι × Fin (5 * 2^r + 2))
    (ρ : Restriction (m+b) m (n+b) n) :
    FD r (netLists n G mk Hb) i ρ = (FbNet r G mk Hb i).map (Term.pull ρ) := by
  unfold FD FbNet
  rw [netLists_pull, Leaves.oddFN_map]

/-! ## A concrete class map with the class link -/

/-- **The original-degree classes of the original term `Jt i`** (MS l. 19), on the original
board and independent of `ρ`: a vertex is in a class only if it is heavy (degree `> θ`) in `Jt i`;
its class is the dyadic degree bucket `log₂ (side / deg)`.

**Variant**: the low-degree threshold is `θ = εM/(2t)` (as in `SBad`), not the text's `δ_min·M`
(lead's ruling, 23 Dec: keep the variant).  Where `hqueryL_MS` is applied, `Jt i` must be `C(J)`
of the original term (its edges not at `H(J)`), not the whole forbidden set (referee). -/
def clsO {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (i : ιs) :
    Vtx (m+b) m → Option ℕ
  | .inl x => if x ∈ TheoremP.Light.Classes.heavy (Jt i) univ univ θ then
      some (Nat.log 2 (m / ((Jt i).filter fun e => e.1 = x).card)) else none
  | .inr y => if y ∈ TheoremP.Light.Classes.heavyCol (Jt i) univ univ θ then
      some (Nat.log 2 ((m+b) / ((Jt i).filter fun e => e.2 = y).card)) else none

/-- The class map read on `ρ`'s free board: the class of a free vertex `w` of the restricted
term `J` is the original class of `ρ.vertex w` in `J`'s original term `src ρ J`. -/
def clsMS {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ)
    (ρ : Restriction (m+b) m (n+b) n) (J : Term (n+b) n) (w : Vtx (n+b) n) : Option ℕ :=
  clsO Jt θ (src ρ J) (ρ.vertex w)

theorem clsMS_row {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ) :
    ∀ ρ J (x : Fin (n+b)), (∃ j, clsMS Jt src θ ρ J (.inl x) = some j) →
      ρ.row x ∈ TheoremP.Light.Classes.heavy (Jt (src ρ J)) univ univ θ := by
  rintro ρ J x ⟨j, hj⟩
  change clsO Jt θ (src ρ J) (.inl (ρ.row x)) = some j at hj
  simp only [clsO] at hj
  split_ifs at hj with h
  exact h

theorem clsMS_col {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ) :
    ∀ ρ J (y : Fin n), (∃ j, clsMS Jt src θ ρ J (.inr y) = some j) →
      ρ.col y ∈ TheoremP.Light.Classes.heavyCol (Jt (src ρ J)) univ univ θ := by
  rintro ρ J y ⟨j, hj⟩
  change clsO Jt θ (src ρ J) (.inr (ρ.col y)) = some j at hj
  simp only [clsO] at hj
  split_ifs at hj with h
  exact h

/-- **`hqueryL` for the class query on `clsMS`** (gated to the good event), for every `ρ`. -/
theorem hqueryL_MS {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t k : ℕ}
    (hk : k = 2^20 * t) (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs)
    (hsrc : ∀ ρ J, src ρ J ∈ Is)
    (pop : Restriction (m+b) m (n+b) n → Term (n+b) n → ℕ → ℝ) (c C tR : ℝ) :
    ∀ ρ st J, (queryG (hnm := hnm) (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
      (fun ρ => TheoremP.D9Classes.classQuery (fun (st : State (n+b) n) w => FreeV st.P w)
        (clsMS Jt src ((m:ℝ)/(2^51*t)) ρ) (pop ρ) c C tR) ρ st J).length ≤ 2 * k :=
  hqueryL_gated hk (clsMS Jt src ((m:ℝ)/(2^51*t))) pop c C tR src hsrc
    (fun ρ _ => clsMS_row Jt src _ ρ) (fun ρ _ => clsMS_col Jt src _ ρ)

end TheoremP.Mobius.Stage
