module

public import TheoremP.D9GateUnion
public import TheoremP.D9Out

@[expose] public section

/-!
# The single-term gate in seed-free form

Prior art checked (22 Dec, 21:58 UTC): the third Lean seat's `single_H2` (`D9Single`) closes the
singleton gate `Σ_{E small} X_E Σ_{U⊆E} ± fOut(E, U, [J], 0) ≡ D_J ℓ_J`, with the tree on seed
`E`; `gate_union` (`D9GateUnion`, this seat) uses the seed-free coefficients
`aG [J] A = c_X f̃_{[J]}(A)`, `f̃(U) = f(U, U)`.  Nothing relates the two.

`seed_gate`: the two singleton gates agree at level `a + 2k`, from `stage_seed`, given H2 at the
small seeds.  For the singleton family the success-`0` weight and the existence weight agree at
every leaf (`singleton_weights`, from `root_labels`).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]

lemma wlsum_congr {α : Type} {q : Poly p (E m n) → Poly p (E m n)} {w w' : α → ZMod p}
    (t : TTree m n α) :
    ∀ {acc}, AtLeaves q (fun l _ => w l = w' l) acc t → wlsum q w acc t = wlsum q w' acc t := by
  induction t with
  | leaf a => intro acc h; simp only [wlsum]; rw [show w a = w' a from h]
  | dead => intro acc _; rfl
  | test e t0 t1 ih0 ih1 => intro acc h; simp only [wlsum]; rw [ih0 h.1, ih1 h.2]
  | star w c ih => intro acc h; simp only [wlsum]; exact sum_congr rfl fun e he => ih e (h e he)
  | force e t ih => intro acc h; exact ih h
  | absent e t ih => intro acc h; exact ih h
  | cut t ih => intro acc h; exact ih h

/-- For a singleton family the success-`0` output is the existence-of-success output. -/
lemma singleton_weights (Eset U : Finset (E m n)) (k : ℕ) (J : Term m n)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    fOut (p := p) Eset U k [J] query sat 0 =
      wlsum (TTree.mcut k) anySuccess 1 (root Eset U k [J] query sat) := by
  unfold fOut
  refine wlsum_congr _ (AtLeaves.mono _ (fun l _ h => ?_) _ _
    (root_labels (p := p) Eset U k [J] query sat))
  obtain ⟨o, st⟩ := l
  cases o with
  | success j =>
    obtain ⟨J', hJ', -⟩ := h.1 j rfl
    have hj : j = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp at hJ'
    subst hj; simp [isSuccess, succW, anySuccess]
  | _ => simp [isSuccess, succW, anySuccess]

variable {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **The singleton gate of `single_H2` equals the seed-free gate of `gate_union`.** -/
theorem seed_gate (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (J : Term m n) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {a cC H : ℕ}
    (hc : J.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hF : ∀ Es ∈ small (m := m) (n := n) k, ∀ U ⊆ Es,
      ∀ T ∈ globalFamily Es U k [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + 2 * k)
      ((∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (fOut (p := p) E' U k [J] query sat 0)) -
        ∑ A ∈ small k, aG (p := p) k query sat x [J] A) := by
  have hsm : ∀ Es ∈ small (m := m) (n := n) k, Es.card < k := fun Es hEs => by
    simp only [small, mem_filter, mem_univ, true_and] at hEs; exact hEs.2
  show ZeroAt S v (a + 2 * k) ((∑ E' ∈ small k, _) - _)
  rw [← sum_sub_distrib]
  refine ZeroAt.sum fun Es hEs => ?_
  simp only [aG, if_pos hEs, c, fT, ← mul_sub, ← sum_sub_distrib, ← mul_sub, mul_sum]
  refine ZeroAt.sum fun U hU => ?_
  have hUE := mem_powerset.mp hU
  have hEk := hsm Es hEs
  have hs := stage_seed (a := a) (c := cC) (H := H) hx Bd hv (subset_refl U) hUE k [J] query sat
    (by simpa using hc) (by omega) h1 (by omega) hsat hquery (by omega)
    (hF U (small_sub k hEs hUE) U (subset_refl U)) (hF Es hEs U hUE)
  have := (hs.left (y := -(-1 : Poly p σ) ^ (Es.card - U.card)) (a := 0)
    (by rw [totalDegree_neg]; exact sign_degree _) (show a + Es.card + k + 0 ≤ a + 2 * k by omega))
  rw [singleton_weights]
  convert this using 1
  ring

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **`hout` of `gate_union`**: a product of coefficients whose union is not a small matching
vanishes, through the board when the union is not a matching, and through the tails of large
matchings (`hbig`, `k ≤ |T| < 2k`) otherwise. -/
theorem gate_hout (hx : EdgeMap S x) (k : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) (F G : List (Term m n)) {L : ℕ} (hL : 6 * k ≤ L)
    (hbig : ∀ T : Finset (E m n), IsMatching T → k ≤ T.card → T.card < 2 * k →
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ∀ A ∈ small (m := m) (n := n) k, ∀ B ∈ small k, A ∪ B ∉ small k →
      ZeroAt S v L (aG (p := p) k query sat x F A * aG k query sat x G B) := by
  intro A hA B hB hAB
  have hsm : ∀ Es ∈ small (m := m) (n := n) k, Es.card < k := fun Es hEs => by
    simp only [small, mem_filter, mem_univ, true_and] at hEs; exact hEs.2
  simp only [aG, if_pos hA, if_pos hB, c]
  set sA := ∑ U ∈ A.powerset, (-1 : Poly p σ) ^ (A.card - U.card) * fT (p := p) k query sat x F U
  set sB := ∑ U ∈ B.powerset, (-1 : Poly p σ) ^ (B.card - U.card) * fT (p := p) k query sat x G U
  have dS : ∀ (fam : List (Term m n)) (T : Finset (E m n)),
      (∑ U ∈ T.powerset, (-1 : Poly p σ) ^ (T.card - U.card) *
        fT (p := p) k query sat x fam U).totalDegree ≤ k := fun fam T =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun U _ => by
      simpa [fT] using deg_mul_le (sign_degree (p := p) (σ := σ) _)
        (wlsum_degree _ x _ _ (root_deg_rename U U k fam query sat)))
  have hcube : ZeroAt S v L (rename x (mon (K := ZMod p) A) * sA * (rename x (mon B) * sB) -
      rename x (mon (K := ZMod p) (A ∪ B)) * (sA * sB)) := by
    refine ZeroAt.cube fun u hu => ?_
    have h := boolMul_mon (p := p) x u hu A B
    simp only [map_sub, map_mul] at h ⊢
    rw [h]; ring
  have hmain : ZeroAt S v L (rename x (mon (K := ZMod p) (A ∪ B)) * (sA * sB)) := by
    by_cases hm : IsMatching (A ∪ B)
    · have hk : k ≤ (A ∪ B).card := by
        by_contra h
        exact hAB (by simp only [small, mem_filter, mem_univ, true_and]; exact ⟨hm, by omega⟩)
      have h2 : (A ∪ B).card < 2 * k :=
        (card_union_le _ _).trans_lt (by have := hsm A hA; have := hsm B hB; omega)
      exact (hbig _ hm hk h2).right (deg_mul_le (dS F A) (dS G B)) (by omega)
    · exact zeroAt_of_ev (by rw [map_mul, hx.ev_nonmatching hm, zero_mul])
  convert hcube.add hmain using 1
  ring

/-- **`gate_union` with `hout` discharged**: the only non-numeric hypotheses are H2 at the small
seeds and the tails of large matchings. -/
theorem gate_union_tails (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F G : List (Term m n)) {a cC H L : ℕ}
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hL1 : a + 2 * k + k ≤ L) (hL6 : 6 * k ≤ L)
    (hF : ∀ fam ∈ [F, G, F ++ G], ∀ U ∈ small k, ∀ T ∈ globalFamily U U k fam query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hbig : ∀ T : Finset (E m n), IsMatching T → k ≤ T.card → T.card < 2 * k →
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v L (∑ A ∈ small k, aG (p := p) k query sat x (F ++ G) A -
      (∑ A ∈ small k, aG k query sat x F A + ∑ A ∈ small k, aG k query sat x G A -
        (∑ A ∈ small k, aG k query sat x F A) * ∑ A ∈ small k, aG k query sat x G A)) :=
  gate_union k query sat hx Bd hv F G hc fit h1 hkH hsat hquery fitH hL1 (by omega) hF
    (gate_hout hx k query sat F G hL6 hbig)

end TheoremP.Mobius.Leaves
