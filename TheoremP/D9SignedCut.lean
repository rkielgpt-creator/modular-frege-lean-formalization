module

public import TheoremP.D9StageK

@[expose] public section

/-!
# The large coefficients of a gate vanish (claim (ii) of the referee's ruling, 21:55 UTC)

Prior art checked (22 Dec, 22:05 UTC): no file on main or on the port branches proves that the
signed seed sum `Σ_{U⊆E} (-1)^{|E|-|U|} f_F(E, U)` vanishes for `|E| ≥ k`; MixedTransfer
l. 44–56 and MixedSwitching l. 52–56 prove it through a joint (signed) tree per `E`, which the
port does not have.  `D9GateUnion.gate_union` and its users carry the consequence as `hout`.

**The argument here needs no joint tree.**  Fix `E`.  The trees `root E U k F …` for `U ⊆ E`
read `U` only in `Eligible` (through `bitZero`, which requires `e ∈ P`) and in `Decided`
(through `P ∩ U`).  So at a node with path state `P`, a whole class `{U ⊆ E : U ∩ P = V}`
takes the same branch.  The invariant `CZ P t`: for every class `V` the signed class sum of
the leaf sums vanishes (`csum`).  It is kept by every node (`force`/`star`/`test`/`absent`/
`cut` are shared by the class; a new edge entering `P` splits a class into finer ones,
`CZ.mono`), and at a leaf it holds because a success leaf has `|P| < k ≤ |E|`, so some bit of
`E` is unrevealed and the class sign sum is `0` (`sign_sum_zero`); other leaves weigh `0`.

`signed_root`: for `k ≤ |E|`, `Σ_{U⊆E} (-1)^{|E|-|U|} wlsum(root E U) = 0` **exactly**.
`c_large`: the gate coefficient `c X f̃_F (E)` with seed-free `f̃` is `≡ 0` at level
`a + |E| + k` for `k ≤ |E|`, from `signed_root` and `stage_seed` (H2 named, as there).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree Stage
variable {m n p : ℕ} [Fact p.Prime]

lemma sign_sum_zero {R : Type*} [CommRing R] (Eset P V : Finset (E m n)) {e : E m n}
    (he : e ∈ Eset) (hP : e ∉ P) :
    ∑ U ∈ Eset.powerset.filter (fun U => U ∩ P = V), (-1 : R) ^ (Eset.card - U.card) = 0 := by
  refine Finset.sum_involution (fun U _ => if e ∈ U then U.erase e else insert e U)
    ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU
    split_ifs with h
    · have h1 := card_erase_of_mem h
      have h2 := card_le_card hU.1
      have h3 : 1 ≤ U.card := card_pos.mpr ⟨e, h⟩
      obtain ⟨d, hd⟩ : ∃ d, Eset.card - (U.erase e).card = d + 1 := ⟨Eset.card - U.card, by omega⟩
      have : Eset.card - U.card = d := by omega
      rw [hd, this, pow_succ]; ring
    · have h1 := card_insert_of_notMem h
      have h2 : (insert e U).card ≤ Eset.card := card_le_card (insert_subset he hU.1)
      obtain ⟨d, hd⟩ : ∃ d, Eset.card - U.card = d + 1 := ⟨Eset.card - (insert e U).card, by omega⟩
      have : Eset.card - (insert e U).card = d := by omega
      rw [hd, this, pow_succ]; ring
  · intro U _ _
    split_ifs with h
    · exact fun h' => (notMem_erase e U) (by rw [h']; exact h)
    · exact fun h' => h (by rw [← h']; exact mem_insert_self e U)
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU ⊢
    split_ifs with h
    · refine ⟨(erase_subset _ _).trans hU.1, ?_⟩
      rw [← hU.2, erase_inter]; exact erase_eq_of_notMem (fun h' => hP (mem_inter.mp h').2)
    · refine ⟨insert_subset he hU.1, ?_⟩
      rw [← hU.2, insert_inter_of_notMem hP]
  · intro U _
    by_cases h : e ∈ U
    · simp [h, insert_erase h]
    · simp [h, erase_insert h]

variable (Eset : Finset (E m n)) (k : ℕ)

/-- The signed class sum: the classes are `{U ⊆ E : U ∩ P = V}`. -/
def csum (P V : Finset (E m n)) (t : Finset (E m n) → TTree m n (Label m n))
    (acc : Poly p (E m n)) : Poly p (E m n) :=
  ∑ U ∈ Eset.powerset.filter (fun U => U ∩ P = V),
    (-1 : Poly p (E m n)) ^ (Eset.card - U.card) * wlsum (mcut k) anySuccess acc (t U)

/-- Every signed class sum vanishes. -/
def CZ (P : Finset (E m n)) (t : Finset (E m n) → TTree m n (Label m n)) : Prop :=
  ∀ V (acc : Poly p (E m n)), csum (p := p) Eset k P V t acc = 0

variable {Eset k}

lemma csum_eq_of {P V : Finset (E m n)} {t s : Finset (E m n) → TTree m n (Label m n)}
    {acc : Poly p (E m n)}
    (h : ∀ U, U ⊆ Eset → U ∩ P = V → t U = s U) :
    csum (p := p) Eset k P V t acc = csum Eset k P V s acc := by
  unfold csum
  refine sum_congr rfl fun U hU => ?_
  simp only [mem_filter, mem_powerset] at hU
  rw [h U hU.1 hU.2]

lemma CZ.mono {P P' : Finset (E m n)} {t : Finset (E m n) → TTree m n (Label m n)}
    (hP : P ⊆ P') (h : CZ (p := p) Eset k P' t) : CZ (p := p) Eset k P t := by
  intro V acc
  unfold csum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun U => U ∩ P') (t := Eset.powerset)
    (fun U hU => by
      simp only [mem_filter, mem_powerset] at hU ⊢
      exact inter_subset_left.trans hU.1)]
  refine sum_eq_zero fun V' _ => ?_
  rw [filter_filter]
  by_cases hV : V' ∩ P = V
  · have : (Eset.powerset.filter fun U => U ∩ P = V ∧ U ∩ P' = V') =
        Eset.powerset.filter fun U => U ∩ P' = V' := by
      ext U
      simp only [mem_filter, mem_powerset]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · intro h
        refine ⟨h.1, ?_, h.2⟩
        rw [← hV, ← h.2, inter_assoc, inter_eq_right.mpr hP]
    rw [this]; exact h V' acc
  · refine sum_eq_zero fun U hU => ?_
    simp only [mem_filter, mem_powerset] at hU
    exfalso; apply hV
    rw [← hU.2.1, ← hU.2.2, inter_assoc, inter_eq_right.mpr hP]

lemma csum_force {P V : Finset (E m n)} (e : E m n) (s : Finset (E m n) → TTree m n (Label m n))
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun U => .force e (s U)) acc = csum Eset k P V s (X e * acc) := by
  simp [csum, wlsum]

lemma csum_absent {P V : Finset (E m n)} (e : E m n) (s : Finset (E m n) → TTree m n (Label m n))
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun U => .absent e (s U)) acc =
      csum Eset k P V s ((1 - X e) * acc) := by
  simp [csum, wlsum]

lemma csum_cut {P V : Finset (E m n)} (s : Finset (E m n) → TTree m n (Label m n))
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun U => .cut (s U)) acc = csum Eset k P V s (mcut k acc) := by
  simp [csum, wlsum]

lemma csum_test {P V : Finset (E m n)} (e : E m n) (s0 s1 : Finset (E m n) → TTree m n (Label m n))
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun U => .test e (s0 U) (s1 U)) acc =
      csum Eset k P V s0 ((1 - X e) * acc) + csum Eset k P V s1 (X e * acc) := by
  simp [csum, wlsum, mul_add, sum_add_distrib]

lemma csum_star {P V : Finset (E m n)} (w : Vtx m n)
    (c : Finset (E m n) → E m n → TTree m n (Label m n)) (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun U => .star w (c U)) acc =
      ∑ e ∈ edgesAt w, csum Eset k P V (fun U => c U e) (X e * acc) := by
  simp only [csum, wlsum, mul_sum]
  exact sum_comm

lemma csum_dead {P V : Finset (E m n)} (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun _ => .dead) acc = 0 := by
  simp [csum, wlsum]

lemma csum_leaf_zero {P V : Finset (E m n)} {a : Label m n} (ha : anySuccess (p := p) a = 0)
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun _ => .leaf a) acc = 0 := by
  simp [csum, wlsum, ha]

lemma csum_leaf_hidden {P V : Finset (E m n)} {a : Label m n} (hE : ¬ Eset ⊆ P)
    (acc : Poly p (E m n)) :
    csum (p := p) Eset k P V (fun _ => .leaf a) acc = 0 := by
  obtain ⟨e, he, hP⟩ := not_subset.mp hE
  simp only [csum, wlsum, ← sum_mul]
  rw [sign_sum_zero Eset P V he hP, zero_mul]

/-! ### The blocks -/

lemma commit_cz {Kf : Finset (E m n) → State m n → TTree m n (Label m n)}
    (hK : ∀ st : State m n, CZ (p := p) Eset k st.P (fun U => Kf U st)) :
    ∀ (es : List (E m n)) (st : State m n),
      CZ (p := p) Eset k st.P (fun U => commit es st (Kf U)) := by
  intro es
  induction es with
  | nil => exact hK
  | cons e es ih =>
    intro st V acc
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]; exact ih st V acc
    · simp only [commit, he, ite_false]
      rw [csum_force]
      exact CZ.mono (subset_insert e st.P)
        (ih { st with P := insert e st.P, log := .commit e :: st.log }) V _

lemma endBlock_cz {Kf : Finset (E m n) → State m n → TTree m n (Label m n)}
    (hK : ∀ st : State m n, st.P.card < k → CZ (p := p) Eset k st.P (fun U => Kf U st)) :
    ∀ st : State m n, CZ (p := p) Eset k st.P (fun U => endBlock k (Kf U) st) := by
  intro st V acc
  simp only [endBlock]
  rw [csum_cut]
  by_cases hc : k ≤ st.P.card
  · simp only [hc, ite_true]; exact csum_leaf_zero rfl _
  · simp only [hc, ite_false]
    exact hK { st with log := .cut st.P st.B :: st.log } (by simpa using hc) V _

lemma starBlock_cz {Kf : Finset (E m n) → State m n → TTree m n (Label m n)}
    (hK : ∀ st : State m n, CZ (p := p) Eset k st.P (fun U => Kf U st)) (isSat : Bool) :
    ∀ (ws : List (Vtx m n)) (st : State m n),
      CZ (p := p) Eset k st.P (fun U => starBlock Eset isSat ws st (Kf U)) := by
  intro ws
  induction ws with
  | nil => exact hK
  | cons w ws ih =>
    intro st V acc
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      rw [csum_star]
      refine sum_eq_zero fun e _ => ?_
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · simp only [h1, and_self, not_false_eq_true, ite_true]
        by_cases h2 : e ∈ st.B
        · simp only [h2, ite_true]
          rw [csum_cut]; exact csum_leaf_zero rfl _
        · simp only [h2, ite_false]
          exact CZ.mono (subset_insert e st.P) (ih { st with P := insert e st.P, log := _ }) V _
      · simp only [h1, ite_false]; exact csum_dead _
    · simp only [starBlock, hf, ite_false]; exact ih st V acc

lemma testBlock_cz {Kf : Finset (E m n) → State m n → TTree m n (Label m n)}
    (hK : ∀ st : State m n, CZ (p := p) Eset k st.P (fun U => Kf U st)) :
    ∀ (es : List (E m n)) (st : State m n),
      CZ (p := p) Eset k st.P (fun U => testBlock Eset k es st (Kf U)) := by
  intro es
  induction es with
  | nil => exact hK
  | cons e es ih =>
    have hnext : ∀ st' : State m n, CZ (p := p) Eset k st'.P (fun U =>
        TTree.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } (Kf U))) := by
      intro st' V acc
      rw [csum_cut]
      by_cases hc : k ≤ st'.P.card
      · simp only [hc, ite_true]; exact csum_leaf_zero rfl _
      · simp only [hc, ite_false]
        exact ih { st' with log := .cut st'.P st'.B :: st'.log } V _
    intro st V acc
    by_cases h1 : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1, ite_true]; exact ih st V acc
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1, h2, ite_true, ite_false]
      rw [csum_force]
      exact CZ.mono (subset_insert e st.P)
        (hnext { st with P := insert e st.P, log := .force e :: st.log }) V _
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1, h2, h3, ite_true, ite_false]
      rw [csum_absent]
      exact hnext { st with B := insert e st.B, log := .absent e :: st.log } V _
    · simp only [testBlock, h1, h2, h3, ite_false]
      rw [csum_test, hnext { st with B := insert e st.B, log := .absent e :: st.log } V _,
        CZ.mono (subset_insert e st.P)
          (hnext { st with P := insert e st.P, log := .present e :: st.log }) V _, add_zero]

/-! ### The class does not see the unrevealed bits -/

lemma eligible_class {U V : Finset (E m n)} {st : State m n} (hU : U ∩ st.P = V)
    (J : Term m n) : Eligible Eset U st J ↔ Eligible Eset V st J := by
  have : ∀ e, bitZero Eset U st e ↔ bitZero Eset V st e := by
    intro e
    simp only [bitZero, ← hU, mem_inter]
    tauto
  simp only [Eligible, this]

lemma candidate_class {U V : Finset (E m n)} {st : State m n} (hU : U ∩ st.P = V) :
    ∀ (F : List (Term m n)) (i : ℕ), candidate Eset U st F i = candidate Eset V st F i := by
  intro F
  induction F with
  | nil => intro i; rfl
  | cons J F ih =>
    intro i
    simp only [candidate, eligible_class hU J, ih]

lemma decided_class {U V : Finset (E m n)} {st : State m n} (hU : U ∩ st.P = V)
    (J : Term m n) : Decided Eset U st J ↔ Decided Eset V st J := by
  have : st.P ∩ U = st.P ∩ V := by
    rw [← hU, inter_comm U, ← inter_assoc, inter_self]
  simp only [Decided, eligible_class hU J, this]

/-! ### The tree -/

variable (Eset k) in
/-- The continuation after the test block of a stage on the candidate `(i, J)`. -/
def K3 (U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel i : ℕ) (J : Term m n) (st3 : State m n) : TTree m n (Label m n) :=
  if Decided Eset U st3 J then .cut (.leaf (.success i, st3))
  else tree Eset U k family query sat fuel
    { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

variable (Eset k) in
/-- The continuation after the commitment block. -/
def Kst (U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel i : ℕ) (J : Term m n) : State m n → TTree m n (Label m n) :=
  endBlock k fun st1 =>
    starBlock Eset false (query st1 J) st1 <| endBlock k fun st2 =>
    testBlock Eset k (J.C.toList) st2 <| endBlock k (K3 Eset k U family query sat fuel i J)

variable (Eset k) in
/-- The continuation after the saturation block. -/
def Kc (U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) (o : Option (ℕ × Term m n)) (st : State m n) : TTree m n (Label m n) :=
  match o with
  | none => .cut (.leaf (.failure, st))
  | some (i, J) => commit ((covering Eset J).toList) { st with log := .stage i :: st.log }
      (Kst Eset k U family query sat fuel i J)

lemma tree_succ_eq (U : Finset (E m n)) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) (st0 : State m n) :
    tree Eset U k family query sat (fuel + 1) st0 =
      starBlock Eset true (sat st0) st0 (endBlock k fun st =>
        Kc Eset k U family query sat fuel (candidate Eset U st family 0) st) := by
  simp only [tree]
  congr 1

lemma tree_cz (hk : k ≤ Eset.card) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st : State m n),
      CZ (p := p) Eset k st.P (fun U => tree Eset U k family query sat fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st V acc
    simp only [tree]
    rw [csum_cut]
    refine csum_leaf_zero ?_ _
    by_cases hc : k ≤ st.P.card <;> simp [hc, anySuccess]
  | succ fuel ih =>
    have hK3 : ∀ i J (st3 : State m n), st3.P.card < k →
        CZ (p := p) Eset k st3.P (fun U => K3 Eset k U family query sat fuel i J st3) := by
      intro i J st3 h3 V3 acc3
      by_cases hd : Decided Eset V3 st3 J
      · refine (csum_eq_of (s := fun _ => .cut (.leaf (.success i, st3))) ?_).trans ?_
        · intro U _ hU
          simp only [K3, ite_cond_eq_true _ _ (eq_true ((decided_class hU J).mpr hd))]
        · rw [csum_cut]
          refine csum_leaf_hidden (fun hsub => ?_) _
          have := card_le_card hsub
          omega
      · refine (csum_eq_of (s := fun U => tree Eset U k family query sat fuel
            { st3 with stage := st3.stage + 1, processed := J :: st3.processed }) ?_).trans
          (ih _ V3 acc3)
        intro U _ hU
        simp only [K3, if_neg (fun h => hd ((decided_class hU J).mp h))]
    have hKst : ∀ i J (st1 : State m n),
        CZ (p := p) Eset k st1.P (fun U => Kst Eset k U family query sat fuel i J st1) := by
      intro i J
      refine endBlock_cz fun st1 _ => ?_
      refine starBlock_cz (Kf := fun U st2 => endBlock k (fun st2 =>
        testBlock Eset k (J.C.toList) st2 <| endBlock k (K3 Eset k U family query sat fuel i J)) st2)
        (endBlock_cz fun st2 _ => ?_) false (query st1 J) st1
      exact testBlock_cz (Kf := fun U => endBlock k (K3 Eset k U family query sat fuel i J))
        (endBlock_cz (hK3 i J)) (J.C.toList) st2
    intro st0
    simp only [tree_succ_eq]
    refine starBlock_cz (Kf := fun U => endBlock k fun st =>
        Kc Eset k U family query sat fuel (candidate Eset U st family 0) st)
      (endBlock_cz ?_) true (sat st0) st0
    intro st _ V acc
    rcases hcv : candidate Eset V st family 0 with _ | ⟨i, J⟩
    · refine (csum_eq_of (s := fun _ => .cut (.leaf (.failure, st))) ?_).trans ?_
      · intro U _ hU
        simp only [candidate_class hU family 0, hcv, Kc]
      · rw [csum_cut]; exact csum_leaf_zero rfl _
    · refine (csum_eq_of (s := fun U => commit ((covering Eset J).toList)
          { st with log := .stage i :: st.log } (Kst Eset k U family query sat fuel i J)) ?_).trans
        (commit_cz (Kf := fun U => Kst Eset k U family query sat fuel i J) (hKst i J)
          ((covering Eset J).toList) { st with log := .stage i :: st.log } V acc)
      intro U _ hU
      simp only [candidate_class hU family 0, hcv, Kc]

/-- **The signed seed sum of the stage trees vanishes for `|E| ≥ k`, exactly.** -/
theorem signed_root (hk : k ≤ Eset.card) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (acc : Poly p (E m n)) :
    ∑ U ∈ Eset.powerset, (-1 : Poly p (E m n)) ^ (Eset.card - U.card) *
      wlsum (mcut k) anySuccess acc (root Eset U k family query sat) = 0 := by
  have h := tree_cz (p := p) hk family query sat (k+1) ⟨∅, ∅, 0, [], []⟩ ∅ acc
  simp only [csum, inter_empty, filter_true_of_mem (fun _ _ => trivial)] at h
  exact h

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

lemma sgn_degree (j : ℕ) : ((-1 : Poly p σ) ^ j).totalDegree ≤ 0 :=
  (totalDegree_pow _ _).trans (by simp [totalDegree_neg])

/-- **H2, seeded form** (lead's ruling, 22:14 UTC): for seed `Es`, `X_{Es∪T} ≡ 0` at level
`2|Es ∪ T|` for every member `T` with `Es ∪ T` a matching and `2|Es ∪ T| ≤ D`. -/
def SeedH2 (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (v : Alg (ZMod p) m n)
    (Es : Finset (E m n)) (𝓕 : Finset (Finset (E m n))) (D : ℕ) : Prop :=
  ∀ T ∈ 𝓕, IsMatching (Es ∪ T) → 2 * (Es ∪ T).card ≤ D →
    ZeroAt S v (2 * (Es ∪ T).card) (rename x (mon (K := ZMod p) (Es ∪ T)))

lemma SeedH2.mono {Es : Finset (E m n)} {𝓕 : Finset (Finset (E m n))} {D D' : ℕ}
    (h : SeedH2 S x v Es 𝓕 D) (hD : D' ≤ D) : SeedH2 S x v Es 𝓕 D' :=
  fun T hT hm hle => h T hT hm (hle.trans hD)

/-- **The seeded form gives the kill form** with offset `2|Es|`, for the members of size
`≤ Dc` when `2(|Es| + Dc) ≤ D`. -/
theorem killF_of_seeded (hx : EdgeMap S x) {Es : Finset (E m n)} {𝓕 : Finset (Finset (E m n))}
    {D Dc : ℕ} (h : SeedH2 S x v Es 𝓕 D) (hD : 2 * (Es.card + Dc) ≤ D) :
    KillF S x v Es 𝓕 Dc (2 * Es.card) := by
  intro T hT hTD z r j hz fit
  have hcube : ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z * rename x (mon T) -
      z * rename x (mon (K := ZMod p) (Es ∪ T))) := by
    refine ZeroAt.cube fun u hu => ?_
    have hb := boolMul_mon (p := p) x u hu Es T
    simp only [map_sub, map_mul] at hb ⊢
    rw [hb]; ring
  have hu := card_union_le Es T
  have hmain : ZeroAt S v j (z * rename x (mon (K := ZMod p) (Es ∪ T))) := by
    by_cases hm : IsMatching (Es ∪ T)
    · exact (h T hT hm (by omega)).left hz (by omega)
    · exact zeroAt_of_ev (by rw [map_mul, hx.ev_nonmatching hm, mul_zero])
  convert hcube.add hmain using 1
  ring

/-- **Claim (ii) of the referee's ruling**: the gate coefficient at a seed of size `≥ k`
vanishes, at level `a + |E| + k`.  From `signed_root` (exact) and `stage_seed_K` (each seed-free
output `f̃(U)` against the seed-`E` output, under `X_E`); H2 in kill form
(`KillF`, the interface; suppliers `killF_of_old`, `killF_of_seeded`), for the seeds `U ⊆ E`
and for `E`. -/
theorem c_large (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (k : ℕ) (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (F : List (Term m n)) {Es : Finset (E m n)} (hk : k ≤ Es.card) {a cC H : ℕ}
    (hc : ∀ J ∈ F, J.C.card ≤ cC) (hcH : cC ≤ H) (fit : 2 * (k + cC) + 2 * Es.card ≤ a)
    (h1 : 1 ≤ H) (hE : Es.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : 2 * (k + H) + 2 * Es.card ≤ a)
    (hFV : ∀ U ⊆ Es, KillF S x v U (globalFamily U U k F query sat) (k + H) (2 * U.card))
    (hFT : ∀ U ⊆ Es, KillF S x v Es (globalFamily Es U k F query sat) (k + H) (2 * Es.card)) :
    ZeroAt S v (a + Es.card + k)
      (c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x F) Es) := by
  set g : Finset (E m n) → Poly p σ := fun U =>
    rename x (wlsum (TTree.mcut k) anySuccess 1 (root Es U k F query sat))
  have h0 : ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) * g U = 0 := by
    have := congrArg (rename x) (signed_root (p := p) hk F query sat 1)
    simpa [g, map_sum, map_mul, map_pow, map_neg, map_one] using this
  have split : c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x F) Es =
      ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) *
        (rename x (mon (K := ZMod p) Es) * (fT (p := p) k query sat x F U - g U)) +
      rename x (mon (K := ZMod p) Es) *
        ∑ U ∈ Es.powerset, (-1 : Poly p σ) ^ (Es.card - U.card) * g U := by
    simp only [c, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    ring
  rw [split, h0, mul_zero, add_zero]
  refine ZeroAt.sum fun U hU => ?_
  have hUE := mem_powerset.mp hU
  have hUc := card_le_card hUE
  have kV : KillF S x v U (globalFamily U U k F query sat) (k + H) (2 * Es.card) :=
    (hFV U hUE).up (by omega)
  have kT := hFT U hUE
  have hs := stage_seed_K (a := a) (c := cC) (H := H) hx Bd hv (subset_refl U) hUE k F query
    sat (by omega) hc (by omega) le_rfl fit h1 hE hsat hquery fitH kV kT
  exact hs.left (sgn_degree _) (by omega)

end TheoremP.Mobius.Leaves
