module

public import TheoremP.D9USumOut
public import TheoremP.D9FailLeaves
public import TheoremP.D9Labels
public import TheoremP.D9Tot
public import TheoremP.D9BlockHeight
public import TheoremP.D9CutFamily

@[expose] public section

/-!
# The chain closed for one term: `hY` of `Board.bottom_mixed` from the singleton trees

`single_closed` composes, for the singleton family `[J]` and every seed `E` (a matching with
`|E| < k`) and every `U ⊆ E`:

* `succ` := `Leaves.singleton_succ` (second Lean seat, `D9Labels`);
* `rest` := `Leaves.singleton_rest`, its failure input from `Stage.root_failure_zeroAt`
  (`D9FailLeaves`), its exhausted input from H5 (`Stage.root_leaves`: no such leaf);
* `tot` := `root_tot_hf` (companion reader, `D9Tot`);
* then `single_of_leaves` (`D9USumOut`), with `ℓ = rename x (unhit J.C)`.

**Named hypotheses that remain** (all per `(E, U)`):
* `hFs`: tails `X_T ≡ 0` at level `2|T|` on `allSupports` of each success leaf;
* `hd`: the degree bound `D` on `acc · diffY C` at success leaves, with `2D + k ≤ a`;
* `hdisc`: discarded leaves are killed by `X_E · en_U · unhit C` (H4);
* `hz`, `hbh0`, `hbh`, `fit`: degree `r₀` of `X_E · en_U · unhit C`, block heights `≤ Hb` at
  the root and after every cut, and `r₀ + 2(kt + Hb) ≤ a`;
* `hF`: tails on `globalFamily` (H2);
* the board `Bd`, `v ∈ S.A 0`, the edge map, `|H(J)| < k`, `A w ⊆ edgesAt w` on `H(J)`.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- `enS` is the second Lean seat's `enU`. -/
lemma enS_eq_enU (U : Finset (E m n)) (J : Term m n) :
    enS p J.A J.H U = Leaves.enU (p := p) U J := rfl

/-- **`hY` of `Board.bottom_mixed` for one term, from the singleton stage trees.** -/
theorem single_closed {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x)
    (hv : v ∈ S.A 0) (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (kt : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {D r₀ Hb a : ℕ} (fitS : 2 * D + k ≤ a)
    (fit : r₀ + 2 * (kt + Hb) ≤ a)
    (hFs : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) _ => l.1 = .success 0 →
        ∀ T ∈ allSupports kt l.2.P l.2.B, ZeroAt S v (2*T.card) (rename x (mon T)))
        (1 : Poly p (E m n)) (root E' U kt [J] query sat))
    (hd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .success 0 → (P * Stage.diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n))
        (root E' U kt [J] query sat))
    (hdisc : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .discarded → ZeroAt S v a (rename x (mon E') *
          (C (Leaves.enU U J) * rename x (Leaves.unhit J.C)) * rename x P)) 1
        (root E' U kt [J] query sat))
    (hz : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      (rename x (mon (K := ZMod p) E') *
        (C (Leaves.enU U J) * rename x (Leaves.unhit J.C))).totalDegree ≤ r₀)
    (hbh0 : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      TTree.bh (root E' U kt [J] query sat) ≤ Hb)
    (hbh : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      TTree.AtCuts (TTree.mcut kt) (fun _ t' => TTree.bh t' ≤ Hb) (1 : Poly p (E m n))
        (root E' U kt [J] query sat))
    (hF : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (Leaves.unhit J.C)) := by
  refine single_of_leaves hx J hk hA kt query sat (ℓ := rename x (Leaves.unhit J.C))
    (fun E' hm hc U hU => ?_) (fun E' hm hc U hU => ?_) (fun E' hm hc U hU => ?_)
  · have hzE : (rename x (mon (K := ZMod p) E')).totalDegree ≤ k :=
      ((totalDegree_rename_le _ _).trans (mon_degree E')).trans hc.le
    exact Leaves.singleton_succ hx E' U kt J query sat hzE fitS (hFs E' hm hc U hU)
      (hd E' hm hc U hU)
  · refine Leaves.singleton_rest E' U kt J query sat
      (root_failure_zeroAt hx hU kt [J] query sat (List.mem_singleton.mpr rfl) v a) ?_
    have h5 := Leaves.atLeaves (p := p) (TTree.mcut kt) _
      (Leaves.mono (fun l hl => hl.1) _ (root_leaves E' U kt [J] query sat)) 1
    refine Leaves.AtLeaves.mono _ (fun l P h ho => ?_) _ _
      (atLeaves_and _ _ _ (hdisc E' hm hc U hU) h5)
    rcases ho with ho | ho
    · exact h.1 ho
    · exact absurd ho h.2
  · exact root_tot_hf hx Bd hv E' U kt [J] query sat _ _ (hz E' hm hc U hU)
      (hbh0 E' hm hc U hU) (hbh E' hm hc U hU) fit (hF E' hm hc U hU)

/-- **The same with H4 discharged**: the discarded leaves are handled by the second Lean
seat's `Leaves.singleton_other`, from tails on their `allSupports` and a degree bound `Dd`. -/
theorem single_closed_tails {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x)
    (hv : v ∈ S.A 0) (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (kt : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {D Dd r₀ Hb a : ℕ} (fitS : 2 * D + k ≤ a)
    (fitD : 2 * Dd + r₀ ≤ a) (fit : r₀ + 2 * (kt + Hb) ≤ a)
    (hFs : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) _ => l.1 = .success 0 →
        ∀ T ∈ allSupports kt l.2.P l.2.B, ZeroAt S v (2*T.card) (rename x (mon T)))
        (1 : Poly p (E m n)) (root E' U kt [J] query sat))
    (hd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .success 0 → (P * Stage.diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n))
        (root E' U kt [J] query sat))
    (hFd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (_ : Poly p (E m n)) =>
        l.1 = .discarded → ∀ T ∈ allSupports kt l.2.P l.2.B,
          ZeroAt S v (2*T.card) (rename x (mon T))) 1 (root E' U kt [J] query sat))
    (hdd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .discarded → P.totalDegree ≤ Dd) 1 (root E' U kt [J] query sat))
    (hz : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      (rename x (mon (K := ZMod p) E') *
        (C (Leaves.enU U J) * rename x (Leaves.unhit J.C))).totalDegree ≤ r₀)
    (hbh0 : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      TTree.bh (root E' U kt [J] query sat) ≤ Hb)
    (hbh : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      TTree.AtCuts (TTree.mcut kt) (fun _ t' => TTree.bh t' ≤ Hb) (1 : Poly p (E m n))
        (root E' U kt [J] query sat))
    (hF : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (Leaves.unhit J.C)) :=
  single_closed hx Bd hv J hk hA kt query sat fitS fit hFs hd
    (fun E' hm hc U hU => Leaves.AtLeaves.mono _ (fun _ _ h ho => h (Or.inl ho)) _ _
      (Leaves.singleton_other hx E' U kt J query sat (hz E' hm hc U hU) fitD
        (hFd E' hm hc U hU) (hdd E' hm hc U hU)))
    hz hbh0 hbh hF

/-- **With the block heights discharged as well** (companion reader's `Stage.root_bh`): the
height hypotheses become `1 ≤ Hb`, `k ≤ Hb + 1` and the lengths of the `sat` and `query`
lists being at most `Hb`. -/
theorem single_closed_bh {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x)
    (hv : v ∈ S.A 0) (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (kt : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {D Dd r₀ Hb a : ℕ} (fitS : 2 * D + k ≤ a)
    (fitD : 2 * Dd + r₀ ≤ a) (fit : r₀ + 2 * (kt + Hb) ≤ a)
    (h1 : 1 ≤ Hb) (hkH : k ≤ Hb + 1) (hsat : ∀ st, (sat st).length ≤ Hb)
    (hquery : ∀ st J', (query st J').length ≤ Hb)
    (hFs : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) _ => l.1 = .success 0 →
        ∀ T ∈ allSupports kt l.2.P l.2.B, ZeroAt S v (2*T.card) (rename x (mon T)))
        (1 : Poly p (E m n)) (root E' U kt [J] query sat))
    (hd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .success 0 → (P * Stage.diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n))
        (root E' U kt [J] query sat))
    (hFd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (_ : Poly p (E m n)) =>
        l.1 = .discarded → ∀ T ∈ allSupports kt l.2.P l.2.B,
          ZeroAt S v (2*T.card) (rename x (mon T))) 1 (root E' U kt [J] query sat))
    (hdd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (P : Poly p (E m n)) =>
        l.1 = .discarded → P.totalDegree ≤ Dd) 1 (root E' U kt [J] query sat))
    (hz : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      (rename x (mon (K := ZMod p) E') *
        (C (Leaves.enU U J) * rename x (Leaves.unhit J.C))).totalDegree ≤ r₀)
    (hF : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (Leaves.unhit J.C)) :=
  single_closed_tails hx Bd hv J hk hA kt query sat fitS fitD fit hFs hd hFd hdd hz
    (fun E' _ hc U _ => (Stage.root_bh (p := p) (Eset := E') (U := U) (k := kt) [J] query sat
      h1 (by omega) hsat hquery).1)
    (fun E' _ hc U _ => (Stage.root_bh (p := p) (Eset := E') (U := U) (k := kt) [J] query sat
      h1 (by omega) hsat hquery).2)
    hF

/-- The degree of the outside factor times the target: `|E| + |C|`. -/
lemma target_degree (x : E m n → σ) (E' : Finset (E m n)) (en : ZMod p) (Cs : Finset (E m n)) :
    (rename x (mon (K := ZMod p) E') *
      (C en * rename x (Leaves.unhit (p := p) Cs))).totalDegree ≤ E'.card + Cs.card := by
  have h1 : (rename x (mon (K := ZMod p) E')).totalDegree ≤ E'.card :=
    (totalDegree_rename_le _ _).trans (mon_degree E')
  have h2 : (Leaves.unhit (p := p) Cs).totalDegree ≤ Cs.card := by
    simpa only [Leaves.unhit, mul_one] using
      (deg_prod (s := Cs) (f := fun c => (1 - X c : Poly p (E m n))) (fun c _ =>
        (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X c).le)))
  have h3 : (C en * rename x (Leaves.unhit (p := p) Cs)).totalDegree ≤ Cs.card :=
    (totalDegree_mul _ _).trans (by
      have := totalDegree_C (σ := σ) en
      have := (totalDegree_rename_le x (Leaves.unhit (p := p) Cs)).trans h2
      omega)
  exact (totalDegree_mul _ _).trans (by omega)

/-- **The final form for one term: only tails and numeric fits remain.**  Degrees are
discharged (`target_degree`, second Lean seat's `singleton_succ_k`, `singleton_other_k`),
block heights by `root_bh` (inside `root_tot_hf'`), failure leaves by `root_failure_zeroAt`,
exhausted leaves by H5.  Remaining: tails on `allSupports` of success and of discarded
leaves (`hFs`, `hFd`), tails on `globalFamily` (`hF`, H2), and
`2(kt + |C|) + k ≤ a`, `k + |C| + 2(kt + Hb) ≤ a`, `1 ≤ Hb`, `k ≤ Hb + 1`, list lengths. -/
theorem single_final {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x)
    (hv : v ∈ S.A 0) (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (kt : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Hb a : ℕ} (fitS : 2 * (kt + J.C.card) + k ≤ a)
    (fit : k + J.C.card + 2 * (kt + Hb) ≤ a)
    (h1 : 1 ≤ Hb) (hkH : k ≤ Hb + 1) (hsat : ∀ st, (sat st).length ≤ Hb)
    (hquery : ∀ st J', (query st J').length ≤ Hb)
    (hFs : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (_ : Poly p (E m n)) =>
        l.1 = .success 0 →
        ∀ T ∈ allSupports kt l.2.P l.2.B, ZeroAt S v (2*T.card) (rename x (mon T)))
        (1 : Poly p (E m n)) (root E' U kt [J] query sat))
    (hFd : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      Leaves.AtLeaves (TTree.mcut kt) (fun (l : Label m n) (_ : Poly p (E m n)) =>
        l.1 = .discarded → ∀ T ∈ allSupports kt l.2.P l.2.B,
          ZeroAt S v (2*T.card) (rename x (mon T))) 1 (root E' U kt [J] query sat))
    (hF : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (Leaves.unhit J.C)) := by
  have hzT : ∀ (E' U : Finset (E m n)), E'.card < k →
      (rename x (mon (K := ZMod p) E') *
        (C (Leaves.enU U J) * rename x (Leaves.unhit (p := p) J.C))).totalDegree ≤
        k + J.C.card :=
    fun E' U hc => (target_degree x E' _ J.C).trans (by omega)
  refine single_of_leaves hx J hk hA kt query sat (ℓ := rename x (Leaves.unhit J.C))
    (fun E' hm hc U hU => ?_) (fun E' hm hc U hU => ?_) (fun E' hm hc U hU => ?_)
  · have hzE : (rename x (mon (K := ZMod p) E')).totalDegree ≤ k :=
      ((totalDegree_rename_le _ _).trans (mon_degree E')).trans hc.le
    exact Leaves.singleton_succ_k hx E' U kt J query sat hzE fitS (hFs E' hm hc U hU)
  · exact Leaves.singleton_rest E' U kt J query sat
      (root_failure_zeroAt hx hU kt [J] query sat (List.mem_singleton.mpr rfl) v a)
      (Leaves.singleton_other_k hx E' U kt J query sat (hzT E' U hc) (by omega)
        (hFd E' hm hc U hU))
  · exact root_tot_hf' hx Bd hv E' U kt [J] query sat _ _ (hzT E' U hc) h1 (by omega) hsat
      hquery fit (hF E' hm hc U hU)

/-- **One term, with H2 as the only non-ambient, non-numeric hypothesis.**  The leaf tails of
`single_final` follow from the tails on `globalFamily` by the second Lean seat's
`Leaves.root_leaves_family` (every leaf's `allSupports` is part of `globalFamily`). -/
theorem single_H2 {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x)
    (hv : v ∈ S.A 0) (J : Term m n) (hk : J.H.card < k) (hA : ∀ w ∈ J.H, J.A w ⊆ edgesAt w)
    (kt : ℕ) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {Hb a : ℕ} (fitS : 2 * (kt + J.C.card) + k ≤ a)
    (fit : k + J.C.card + 2 * (kt + Hb) ≤ a)
    (h1 : 1 ≤ Hb) (hkH : k ≤ Hb + 1) (hsat : ∀ st, (sat st).length ≤ Hb)
    (hquery : ∀ st J', (query st J').length ≤ Hb)
    (hF : ∀ E' : Finset (E m n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
      ∀ T ∈ globalFamily E' U kt [J] query sat,
        ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a
      (∑ E' : Finset (E m n) with IsMatching E' ∧ E'.card < k,
          rename x (mon E') * ∑ U ∈ E'.powerset, (-1 : Poly p σ) ^ (E'.card - U.card) *
            rename x (Leaves.fOut (p := p) E' U kt [J] query sat 0) -
        rename x (allowedProd (p := p) J.A J.H) * rename x (Leaves.unhit J.C)) :=
  single_final hx Bd hv J hk hA kt query sat fitS fit h1 hkH hsat hquery
    (fun E' hm hc U hU => Leaves.AtLeaves.mono _
      (fun _ _ h _ T hT => hF E' hm hc U hU T (h hT)) _ _
      (Leaves.root_leaves_family (p := p) E' U kt [J] query sat))
    (fun E' hm hc U hU => Leaves.AtLeaves.mono _
      (fun _ _ h _ T hT => hF E' hm hc U hU T (h hT)) _ _
      (Leaves.root_leaves_family (p := p) E' U kt [J] query sat))
    hF

end TheoremP.Mobius
