module

public import TheoremP.D9SeedGate
public import TheoremP.D9Single

@[expose] public section

/-!
# The singleton gate is idempotent (`hG` of `union_sel`)

Prior art checked (22 Dec, 21:55 UTC): `D9Join.union_sel` / `union_sel_Y` take
`hG : g_G·g_G − g_G ≡ 0`; no file proves it for the stage-tree gates.

* `idem_of_close` (generic): if `g ≡ rename x P` at level `a` and `P·P − P` vanishes on every
  matching (so `S.ev (rename x (P·P − P)) = 0` by `EdgeMap.identity`), then `g·g − g ≡ 0` at
  `a + d`, `d` bounding the degrees.
* `table_Dl_idem`: on a matching, `D_J·ℓ_J` takes a value in `{0, 1}` (`table_allowedProd`).
* `gate_idem`: for the seed-free singleton gate `g = Σ_{A small} aG [J] A`, from `single_H2`
  (third Lean seat) and `seed_gate`, `g·g − g ≡ 0` at level `a + 2k + (2k + |C(J)|)`; only H2 at
  the small seeds.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **Idempotence from closeness to a 0/1-valued polynomial.** -/
theorem idem_of_close (hx : EdgeMap S x) {g : Poly p σ} {P : Poly p (E m n)} {a d : ℕ}
    (hP : ∀ M, IsMatching M → table (P * P - P) M = 0)
    (h : ZeroAt S v a (g - rename x P)) (dg : g.totalDegree ≤ d)
    (dP : (rename x P).totalDegree ≤ d) :
    ZeroAt S v (a + d) (g * g - g) := by
  have h0 : S.ev (rename x (P * P - P)) = 0 :=
    hx.identity (P := P * P - P) le_rfl (fun M hM _ => hP M hM)
  have hd : (g + rename x P - 1).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le (deg_add_le' dg dP) (by simp))
  have t1 := h.right hd le_rfl
  have t2 : ZeroAt S v (a + d) (rename x (P * P - P)) := by rw [ZeroAt, h0]; simp
  convert t1.add t2 using 1
  simp only [map_sub, map_mul]
  ring

lemma idem01 {t : ZMod p} (h : t * t = t) : t * t - t = 0 := by rw [h, sub_self]

/-- On a matching, `D_J·ℓ_J` takes a `0/1` value. -/
lemma table_Dl_idem {J : Term m n} (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w) {M : Finset (E m n)}
    (hM : IsMatching M) :
    table (allowedProd (p := p) J.A J.H * Leaves.unhit J.C *
      (allowedProd (p := p) J.A J.H * Leaves.unhit J.C) -
      allowedProd (p := p) J.A J.H * Leaves.unhit J.C) M = 0 := by
  have hD := table_allowedProd (p := p) hM hA
  have hl : table (Leaves.unhit (p := p) J.C) M * table (Leaves.unhit (p := p) J.C) M =
      table (Leaves.unhit (p := p) J.C) M := by
    simp only [Leaves.unhit, table, map_prod, map_sub, map_one, eval_X, point, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have hd : table (allowedProd (p := p) J.A J.H) M * table (allowedProd (p := p) J.A J.H) M =
      table (allowedProd (p := p) J.A J.H) M := by
    rw [hD]; unfold enS; split_ifs <;> simp
  simp only [table, map_sub, map_mul] at hl hd ⊢
  set a := eval (point M) (allowedProd (p := p) J.A J.H)
  set b := eval (point M) (Leaves.unhit (p := p) J.C)
  have : a * b * (a * b) = a * b := by
    calc a * b * (a * b) = (a * a) * (b * b) := by ring
      _ = a * b := by rw [hd, hl]
  rw [this, sub_self]

/-- **The seed-free singleton gate is idempotent** (`hG` of `union_sel` for `G = [J]`). -/
theorem gate_idem (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0) (k : ℕ)
    (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {a H : ℕ} (fit : 2 * (k + J.C.card) + k ≤ a) (fit2 : k + J.C.card + 2 * (k + H) ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J', (query st J').length ≤ H)
    (hF : ∀ Es ∈ Leaves.small (m := m) (n := n) k, ∀ U ⊆ Es,
      ∀ T ∈ globalFamily Es U k [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + 2 * k + (2 * k + J.C.card))
      ((∑ A ∈ Leaves.small k, Leaves.aG (p := p) k query sat x [J] A) *
        (∑ A ∈ Leaves.small k, Leaves.aG (p := p) k query sat x [J] A) -
        ∑ A ∈ Leaves.small k, Leaves.aG (p := p) k query sat x [J] A) := by
  have hsm : ∀ Es ∈ Leaves.small (m := m) (n := n) k, Es.card < k := fun Es hEs => by
    simp only [Leaves.small, mem_filter, mem_univ, true_and] at hEs; exact hEs.2
  have hS := single_H2 (k := k) hx Bd hv J hk hA k query sat (Hb := H) (a := a) fit fit2 h1
    (by omega) hsat hquery (fun E' hm hc U hU => hF E' (by
      simp only [Leaves.small, mem_filter, mem_univ, true_and]; exact ⟨hm, hc⟩) U hU)
  have hG := Leaves.seed_gate (a := a) (cC := J.C.card) (H := H) hx Bd hv k J query sat le_rfl
    fit h1 hkH hsat hquery (by omega) hF
  have hclose : ZeroAt S v (a + 2 * k) (∑ A ∈ Leaves.small k, Leaves.aG (p := p) k query sat x [J] A -
      rename x (allowedProd (p := p) J.A J.H * Leaves.unhit J.C)) := by
    have := (hS.up (show a ≤ a + 2 * k by omega)).sub hG
    rw [map_mul]
    convert this using 1
    simp only [Leaves.small]
    ring
  refine idem_of_close hx (fun M hM => table_Dl_idem hA hM) hclose ?_ ?_
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun A hA' => ?_)
    simp only [Leaves.aG, if_pos hA']
    refine (c_degree (Leaves.mon_rename_degree x) fun U _ =>
      Leaves.wlsum_degree _ x _ _ (Leaves.root_deg_rename U U k [J] query sat)).trans ?_
    have := hsm A hA'; omega
  · rw [map_mul]
    have hu : (Leaves.unhit (p := p) J.C).totalDegree ≤ J.C.card := by
      unfold Leaves.unhit
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ c ∈ J.C, (1 - X (R := ZMod p) c).totalDegree ≤ ∑ _c ∈ J.C, 1 :=
            Finset.sum_le_sum fun c _ =>
              (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X _).le)
        _ = J.C.card := by simp
    refine (deg_mul_le ((totalDegree_rename_le _ _).trans (allowedProd_degree _ _))
      ((totalDegree_rename_le _ _).trans hu)).trans (by omega)

end TheoremP.Mobius
