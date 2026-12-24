module

public import TheoremP.TheoremE
public import TheoremP.GraphPHP

@[expose] public section

/-!
# Corollary Rk_B: rank with surplus (notes `lines/L5-ac0p-frege/HARVEST-3.md` §2)

`Rk P M`: the CNF form of `AB′ = I_P` over `F_p`, for `0/1` matrices `A` (`P × Fin M`) and
`B′` (`Fin M × P`).  The note writes each entry with a `MOD_p` gate,
`MOD_{p,δ_ij}(A_{i1} ∧ B′_{1j}, …)`; Xiao's system takes CNF axioms only, so here each
entry is written with **extension variables** (a reformulation, stated in the PR):
* `pr i j h ↔ A_{ih} ∧ B′_{hj}` (three clauses);
* prefix counters `c i j k r` ("`∑_{h<k} pr i j h ≡ r`"): `c i j 0 0`, the two transitions
  `c_k^r ∧ pr_k → c_{k+1}^{r+1}`, `c_k^r ∧ ¬pr_k → c_{k+1}^r`, exclusivity
  `¬c_k^r ∨ ¬c_k^{r′}`, and the output `c i j M δ_ij`.
Every clause has width `≤ 3`.  The formula is unsatisfiable exactly when `AB′ = I_P` is
impossible over `F_p`, e.g. when `|P| > M`.

**Lemma Rk** (`FEval.rk`): an evaluation of functional pigeonhole with pigeons `P` and holes
`Fin M` gives one of `Rk P M` through the same degree (Theorem C, form C2: `A := X`,
`B′ := Xᵀ`, `pr i i h := x_{ih}`, `pr i j h := 0` for `i ≠ j`, `c i i k 1 := ∑_{h<k} x_{ih}`,
`c i i k 0 := 1 − ∑_{h<k} x_{ih}`, `c i j k 0 := 1` for `i ≠ j`, the other counters `0`).
The off-diagonal entries use the hole clauses, the diagonal ones the functional and pigeon
clauses; no onto clause is used, so the surplus `|P| − M` is arbitrary.

**Corollary Rk_B** (`corollaryRk`): with Theorem E's evaluations (Theorem P's, block copies,
deleted pigeons), for every surplus.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

section RkDef
variable (p : ℕ) (P : Type) (M : ℕ)

/-- Variables: entries of `A`, entries of `B′`, products, prefix counters. -/
abbrev RkV := (P × Fin M) ⊕ (Fin M × P) ⊕ (P × P × Fin M) ⊕ (P × P × Fin (M + 1) × Fin p)

variable {p P M}

def vA (i : P) (h : Fin M) : RkV p P M := .inl (i, h)
def vB (h : Fin M) (j : P) : RkV p P M := .inr (.inl (h, j))
def vPr (i j : P) (h : Fin M) : RkV p P M := .inr (.inr (.inl (i, j, h)))
def vC (i j : P) (k : Fin (M + 1)) (r : Fin p) : RkV p P M := .inr (.inr (.inr (i, j, k, r)))

variable [Fact p.Prime]

lemma prime_pos' : 0 < p := (Fact.out : p.Prime).pos
lemma prime_two_le' : 2 ≤ p := (Fact.out : p.Prime).two_le

/-- Residue `0`, `1`, successor. -/
def r0 : Fin p := ⟨0, prime_pos'⟩
def r1 : Fin p := ⟨1, prime_two_le'⟩
def nxt (r : Fin p) : Fin p := ⟨(r.val + 1) % p, Nat.mod_lt _ prime_pos'⟩

/-- `δ_ij`. -/
def rδ (i j : P) : Fin p := if i = j then r1 else r0

variable (p P M)

/-- **The rank principle `AB′ = I_P` over `F_p`, as a CNF.** -/
def Rk : CNF (RkV p P M) :=
  {C | ∃ i j h, C = {(vPr i j h, false), (vA i h, true)}} ∪
  {C | ∃ i j h, C = {(vPr i j h, false), (vB h j, true)}} ∪
  {C | ∃ i j h, C = {(vPr i j h, true), (vA i h, false), (vB h j, false)}} ∪
  {C | ∃ i j, C = {(vC i j 0 r0, true)}} ∪
  {C | ∃ i j, ∃ h : Fin M, ∃ r, C = {(vC i j h.castSucc r, false), (vPr i j h, false),
      (vC i j h.succ (nxt r), true)}} ∪
  {C | ∃ i j, ∃ h : Fin M, ∃ r, C = {(vC i j h.castSucc r, false), (vPr i j h, true),
      (vC i j h.succ r, true)}} ∪
  {C | ∃ i j k r r', r ≠ r' ∧ C = {(vC i j k r, false), (vC i j k r', false)}} ∪
  {C | ∃ i j, C = {(vC i j (Fin.last M) (rδ i j), true)}}

end RkDef

/-! ## The substitution -/

section RkSubst
variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {M : ℕ}

/-- Row `i` up to (not including) `k`. -/
def rS (i : P) (k : ℕ) : Finset (P × Fin M) := (univ.filter fun h : Fin M => h.val < k).image (i, ·)

/-- The route sets. -/
def rkSet : RkV p P M → Finset (P × Fin M)
  | .inl (i, h) => {(i, h)}
  | .inr (.inl (h, j)) => {(j, h)}
  | .inr (.inr (.inl (i, j, h))) => if i = j then {(i, h)} else ∅
  | .inr (.inr (.inr (i, j, k, r))) => if i = j ∧ (r = r1 ∨ r = r0) then rS i k.val else ∅

/-- Which counters are `1 − ∑`. -/
def rkNeg : RkV p P M → Bool
  | .inr (.inr (.inr (_, _, _, r))) => decide (r = r0)
  | _ => false

/-- The substitution. -/
def rkSub (y : RkV p P M) : MvPolynomial (P × Fin M) (ZMod p) :=
  if rkNeg y then 1 - ∑ x ∈ rkSet y, X x else ∑ x ∈ rkSet y, X x

/-- `S_{i,k} = ∑_{h<k} x_{ih}`. -/
def Sk (i : P) (k : ℕ) : MvPolynomial (P × Fin M) (ZMod p) :=
  ∑ h ∈ univ.filter (fun h : Fin M => h.val < k), X (i, h)

lemma sum_rS (i : P) (k : ℕ) :
    ∑ x ∈ rS (M := M) i k, (X x : MvPolynomial (P × Fin M) (ZMod p)) = Sk i k :=
  sum_image fun _ _ _ _ h => (Prod.mk.inj h).2

lemma r1_ne_r0 : (r1 : Fin p) ≠ r0 := by
  intro h; have := congrArg Fin.val h; simp [r1, r0] at this

lemma rkSub_A (i : P) (h : Fin M) : rkSub (p := p) (vA i h) = X (i, h) := by
  simp [rkSub, rkSet, rkNeg, vA]

lemma rkSub_B (h : Fin M) (j : P) : rkSub (p := p) (vB h j) = X (j, h) := by
  simp [rkSub, rkSet, rkNeg, vB]

lemma rkSub_Pr (i j : P) (h : Fin M) :
    rkSub (p := p) (vPr i j h) = if i = j then X (i, h) else 0 := by
  simp only [rkSub, rkSet, rkNeg, vPr, Bool.false_eq_true, if_false]
  split_ifs <;> simp

lemma rkSub_C1 (i : P) (k : Fin (M + 1)) : rkSub (p := p) (vC i i k r1) = Sk i k.val := by
  simp [rkSub, rkSet, rkNeg, vC, r1_ne_r0, sum_rS]

lemma rkSub_C0 (i : P) (k : Fin (M + 1)) : rkSub (p := p) (vC i i k r0) = 1 - Sk i k.val := by
  simp [rkSub, rkSet, rkNeg, vC, sum_rS]

lemma rkSub_Cother (i : P) (k : Fin (M + 1)) (r : Fin p) (h1 : r ≠ r1) (h0 : r ≠ r0) :
    rkSub (p := p) (vC i i k r) = 0 := by
  simp [rkSub, rkSet, rkNeg, vC, h1, h0]

lemma rkSub_Coff0 {i j : P} (hij : i ≠ j) (k : Fin (M + 1)) :
    rkSub (p := p) (vC i j k r0) = 1 := by
  simp [rkSub, rkSet, rkNeg, vC, hij]

lemma rkSub_Coff {i j : P} (hij : i ≠ j) (k : Fin (M + 1)) (r : Fin p) (h0 : r ≠ r0) :
    rkSub (p := p) (vC i j k r) = 0 := by
  simp [rkSub, rkSet, rkNeg, vC, hij, h0]

lemma Sk_zero (i : P) : Sk (M := M) (p := p) i 0 = 0 := by simp [Sk]

lemma Sk_succ (i : P) (h : Fin M) :
    Sk (p := p) i (h.val + 1) = Sk i h.val + X (i, h) := by
  unfold Sk
  have : univ.filter (fun h' : Fin M => h'.val < h.val + 1) =
      insert h (univ.filter fun h' : Fin M => h'.val < h.val) := by
    ext h'; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hh; rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hh | hh
      · exact Or.inr hh
      · exact Or.inl (Fin.ext hh)
    · rintro (rfl | hh) <;> omega
  rw [this, sum_insert (by simp), add_comm]

lemma Sk_all (i : P) : Sk (p := p) i M = ∑ h : Fin M, X (i, h) := by
  unfold Sk; congr 1; ext h; simp [h.isLt]

lemma deg_Sk_le (i : P) (k : ℕ) : (Sk (M := M) (p := p) i k).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => by simp [totalDegree_X])

lemma deg_one_sub_le {g : MvPolynomial (P × Fin M) (ZMod p)} (h : g.totalDegree ≤ 1) :
    (1 - g).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp) h)

lemma deg_rkSub_le (y : RkV p P M) : (rkSub (p := p) y).totalDegree ≤ 1 := by
  have hs : (∑ x ∈ rkSet (p := p) y, (X x : MvPolynomial (P × Fin M) (ZMod p))).totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => by simp [totalDegree_X])
  unfold rkSub; split_ifs
  · exact deg_one_sub_le hs
  · exact hs

end RkSubst

/-! ## The kills -/

section RkKill
variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {M D : ℕ}

lemma violation_one {σ : Type} [DecidableEq σ] (l : Lit σ) : violation p ({l} : Finset (Lit σ)) = 1 - litVal p l := by
  simp [violation]

lemma violation_two {σ : Type} [DecidableEq σ] {l l' : Lit σ} (h : l ≠ l') :
    violation p ({l, l'} : Finset (Lit σ)) = (1 - litVal p l) * (1 - litVal p l') := by
  unfold violation; rw [prod_pair h]

lemma violation_three {σ : Type} [DecidableEq σ] {l l' l'' : Lit σ} (h1 : l ≠ l') (h2 : l ≠ l'') (h3 : l' ≠ l'') :
    violation p ({l, l', l''} : Finset (Lit σ)) =
      (1 - litVal p l) * ((1 - litVal p l') * (1 - litVal p l'')) := by
  unfold violation
  rw [prod_insert (by simp [h1, h2]), prod_pair h3]

lemma bind_pos {σ τ : Type} (s : σ → MvPolynomial τ (ZMod p)) (v : σ) :
    bind₁ s (1 - litVal p (v, true)) = 1 - s v := by simp [litVal]

lemma bind_neg {σ τ : Type} (s : σ → MvPolynomial τ (ZMod p)) (v : σ) :
    bind₁ s (1 - litVal p (v, false)) = s v := by simp [litVal]

lemma nxt_r0 : nxt (r0 : Fin p) = r1 := by
  ext; simp [nxt, r0, r1, Nat.mod_eq_of_lt prime_two_le']

lemma Killed.sub {σ : Type} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {U : Submodule (ZMod p) V} {A : Action σ U D} {g g' : MvPolynomial σ (ZMod p)}
    (h : Killed A g) (h' : Killed A g') : Killed A (g - g') := by
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod p) g']; exact h.add (h'.smul _)

variable (E : FEval p P (Fin M) D) (hD : 4 ≤ D)
include hD

lemma kq {g : MvPolynomial (P × Fin M) (ZMod p)} (hR : RKill E.A 2 g)
    (q : MvPolynomial (P × Fin M) (ZMod p)) (hq : q.totalDegree ≤ 2) : Killed E.A (q * g) :=
  hR q (by omega)

lemma rk_pair (i : P) {h h' : Fin M} (hne : h ≠ h') : RKill E.A 2 (X (i, h) * X (i, h')) :=
  RKill.of_killed (E.killed_pair (by simp [hne]) (Or.inl rfl))
    ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))

omit hD in
lemma rk_cube (x : P × Fin M) : RKill E.A 2 (X x * (1 - X x)) := by
  refine RKill.of_cube ?_ (fun y hy => ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := deg_one_sub_le (p := p) (g := X x) (by simp [totalDegree_X])
    simp only [totalDegree_X]; omega
  · simp [mul_sub, hy x]

lemma rk_SS (i : P) (k : ℕ) : RKill E.A 2 (Sk i k * (1 - Sk i k)) := by
  have h := rkill_sum_sq (A := E.A) (T := rS (M := M) i k) (by omega) (fun x hx x' hx' hne =>
    E.killed_pair hne (Or.inl (by
      obtain ⟨_, -, rfl⟩ := mem_image.mp hx; obtain ⟨_, -, rfl⟩ := mem_image.mp hx'; rfl)))
  rw [sum_rS] at h
  have : Sk (p := p) (M := M) i k * (1 - Sk i k) = (-1 : ZMod p) • (Sk i k ^ 2 - Sk i k) := by
    rw [neg_one_smul]; ring
  rw [this]; exact h.smul _

lemma rk_Sx (i : P) (k : ℕ) (h : Fin M) (hk : k ≤ h.val) : RKill E.A 2 (Sk i k * X (i, h)) := by
  rw [Sk, sum_mul]
  refine RKill.sum _ fun h' hh' => rk_pair E hD i ?_
  intro e; subst e; simp at hh'; omega


omit hD in
lemma deg1 {g : MvPolynomial (P × Fin M) (ZMod p)} (h : g.totalDegree ≤ 1) : g.totalDegree ≤ 2 := by
  omega

/-- Every substituted clause of `Rk` is killed. -/
theorem rk_sat : ∀ C ∈ Rk p P M, Killed E.A (bind₁ (rkSub (p := p)) (violation p C)) := by
  have hX1 : ∀ x : P × Fin M, (X x : MvPolynomial (P × Fin M) (ZMod p)).totalDegree ≤ 1 :=
    fun x => by simp [totalDegree_X]
  have hS1 : ∀ (i : P) (k : ℕ), (Sk (M := M) (p := p) i k).totalDegree ≤ 1 :=
    fun i k => deg_Sk_le i k
  rintro C (((((((⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩) | ⟨i, j, h, rfl⟩) | ⟨i, j, rfl⟩) |
    ⟨i, j, h, r, rfl⟩) | ⟨i, j, h, r, rfl⟩) | ⟨i, j, k, r, r', hr, rfl⟩) | ⟨i, j, rfl⟩)
  · -- `pr → a`
    rw [violation_two (by simp [vPr, vA]), map_mul, bind_neg, bind_pos, rkSub_Pr, rkSub_A]
    split_ifs with hij
    · subst hij; simpa using kq E hD (rk_cube E (i, h)) 1 (by simp)
    · rw [zero_mul]; exact killed_zero
  · -- `pr → b`
    rw [violation_two (by simp [vPr, vB]), map_mul, bind_neg, bind_pos, rkSub_Pr, rkSub_B]
    split_ifs with hij
    · subst hij; simpa using kq E hD (rk_cube E (i, h)) 1 (by simp)
    · rw [zero_mul]; exact killed_zero
  · -- `a ∧ b → pr`
    rw [violation_three (by simp [vPr, vA]) (by simp [vPr, vB]) (by simp [vA, vB]), map_mul,
      map_mul, bind_pos, bind_neg, bind_neg, rkSub_Pr, rkSub_A, rkSub_B]
    split_ifs with hij
    · subst hij
      have := kq E hD (rk_cube E (i, h)) (X (i, h)) (deg1 (hX1 _))
      convert this using 1; ring
    · have := E.killed_pair (x := (i, h)) (x' := (j, h)) (by simp [hij]) (Or.inr rfl)
      convert this using 1; ring
  · -- `c_0^0`
    rw [violation_one, bind_pos]
    by_cases hij : i = j
    · subst hij; rw [rkSub_C0, show ((0 : Fin (M + 1)) : ℕ) = 0 from rfl, Sk_zero]; simp
      exact killed_zero
    · rw [rkSub_Coff0 hij]; simp; exact killed_zero
  · -- `c_k^r ∧ pr_k → c_{k+1}^{r+1}`
    rw [violation_three (by simp [vC, vPr]) (by simp) (by simp), map_mul, map_mul, bind_neg,
      bind_neg, bind_pos, rkSub_Pr]
    split_ifs with hij
    · subst hij
      have hc : (Fin.castSucc h : ℕ) = h.val := rfl
      have hs : (Fin.succ h : ℕ) = h.val + 1 := rfl
      by_cases h1 : r = r1
      · subst h1
        rw [rkSub_C1, hc]
        have := kq E hD (rk_Sx E hD i h.val h le_rfl) (1 - rkSub (vC i i h.succ (nxt r1)))
          (deg1 (deg_one_sub_le (deg_rkSub_le _)))
        convert this using 1; ring
      by_cases h0 : r = r0
      · subst h0
        rw [rkSub_C0, nxt_r0, rkSub_C1, hc, hs, Sk_succ]
        have k1 := kq E hD (rk_cube E (i, h)) (1 - Sk i h.val) (deg1 (deg_one_sub_le (hS1 _ _)))
        have k2 := kq E hD (rk_Sx E hD i h.val h le_rfl) (1 - Sk i h.val)
          (deg1 (deg_one_sub_le (hS1 _ _)))
        convert TheoremP.Killed.sub k1 k2 using 1; ring
      · rw [rkSub_Cother i _ r h1 h0, zero_mul]; exact killed_zero
    · rw [zero_mul, mul_zero]; exact killed_zero
  · -- `c_k^r ∧ ¬pr_k → c_{k+1}^r`
    rw [violation_three (by simp [vC, vPr]) (by simp) (by simp [vC, vPr]), map_mul, map_mul,
      bind_neg, bind_pos, bind_pos, rkSub_Pr]
    split_ifs with hij
    · subst hij
      have hc : (Fin.castSucc h : ℕ) = h.val := rfl
      have hs : (Fin.succ h : ℕ) = h.val + 1 := rfl
      by_cases h1 : r = r1
      · subst h1
        rw [rkSub_C1, rkSub_C1, hc, hs, Sk_succ]
        have k1 := kq E hD (rk_SS E hD i h.val) (1 - X (i, h)) (deg1 (deg_one_sub_le (hX1 _)))
        have k2 := kq E hD (rk_Sx E hD i h.val h le_rfl) (1 - X (i, h))
          (deg1 (deg_one_sub_le (hX1 _)))
        convert TheoremP.Killed.sub k1 k2 using 1; ring
      by_cases h0 : r = r0
      · subst h0
        rw [rkSub_C0, rkSub_C0, hc, hs, Sk_succ]
        have k1 := kq E hD (rk_SS E hD i h.val) (1 - X (i, h)) (deg1 (deg_one_sub_le (hX1 _)))
        have k2 := kq E hD (rk_cube E (i, h)) (1 - Sk i h.val) (deg1 (deg_one_sub_le (hS1 _ _)))
        convert k1.add k2 using 1; ring
      · rw [rkSub_Cother i _ r h1 h0, zero_mul]; exact killed_zero
    · by_cases h0 : r = r0
      · subst h0; rw [rkSub_Coff0 hij, rkSub_Coff0 hij]; simp; exact killed_zero
      · rw [rkSub_Coff hij _ r h0, zero_mul]; exact killed_zero
  · -- exclusivity
    rw [violation_two (by simp [vC, hr]), map_mul, bind_neg, bind_neg]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : r = r1
      · subst h1
        by_cases h0 : r' = r0
        · subst h0; rw [rkSub_C1, rkSub_C0]
          simpa using kq E hD (rk_SS E hD i k.val) 1 (by simp)
        · rw [rkSub_Cother i _ r' (Ne.symm hr) h0, mul_zero]; exact killed_zero
      by_cases h0 : r = r0
      · subst h0
        by_cases h1' : r' = r1
        · subst h1'; rw [rkSub_C0, rkSub_C1]
          have := kq E hD (rk_SS E hD i k.val) 1 (by simp)
          convert this using 1; ring
        · rw [rkSub_Cother i _ r' h1' (Ne.symm hr), mul_zero]; exact killed_zero
      · rw [rkSub_Cother i _ r h1 h0, zero_mul]; exact killed_zero
    · by_cases h0 : r = r0
      · subst h0; rw [rkSub_Coff hij _ r' (Ne.symm hr), mul_zero]; exact killed_zero
      · rw [rkSub_Coff hij _ r h0, zero_mul]; exact killed_zero
  · -- the output
    rw [violation_one, bind_pos]
    by_cases hij : i = j
    · subst hij
      rw [show rδ i i = (r1 : Fin p) from if_pos rfl, rkSub_C1, Fin.val_last, Sk_all]
      have := (E.total i).smul (-1)
      convert this using 1; rw [neg_one_smul]; ring
    · rw [show rδ i j = (r0 : Fin p) from if_neg hij, rkSub_Coff0 hij, sub_self]
      exact killed_zero

end RkKill

/-- **Lemma Rk.**  An evaluation of functional pigeonhole with pigeons `P` and holes `Fin M`
evaluates `Rk P M` through the same degree. -/
def FEval.rk {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {M D : ℕ} (E : FEval p P (Fin M) D)
    (hD : 4 ≤ D) : WEval p (Rk p P M) D :=
  E.toWEval.pullbackSum (by omega) rkSet rkNeg (fun y x hx x' hx' hne => E.killed_pair hne
    (Or.inl (by
      rcases y with ⟨i, h⟩ | ⟨h, j⟩ | ⟨i, j, h⟩ | ⟨i, j, k, r⟩ <;> simp only [rkSet] at hx hx'
      · rw [mem_singleton.mp hx, mem_singleton.mp hx']
      · rw [mem_singleton.mp hx, mem_singleton.mp hx']
      · split_ifs at hx hx'
        · rw [mem_singleton.mp hx, mem_singleton.mp hx']
        · simp at hx
      · split_ifs at hx hx'
        · obtain ⟨_, -, rfl⟩ := mem_image.mp hx; obtain ⟨_, -, rfl⟩ := mem_image.mp hx'; rfl
        · simp at hx)))
    (fun C hC => Or.inl ⟨by
      rcases hC with (((((((⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
        first | exact card_le_two.trans (by norm_num) | exact card_le_three |
          exact (card_singleton _).le.trans (by norm_num),
      rk_sat E hD C hC⟩)

/-- Renaming the holes of an evaluation along a bijection. -/
def FEval.reindex {p : ℕ} [Fact p.Prime] {P H H' : Type} [Finite P] [Fintype H] [Fintype H']
    {D : ℕ}
    (E : FEval p P H D) (e : H' ≃ H) (hD : 2 ≤ D) : FEval p P H' D where
  V := E.V
  U := E.U
  A := pullAction (k := 1) E.A (fun y => X (y.1, e y.2)) (fun _ => by simp [totalDegree_X]) hD
    (fun y => rkill_X_sq _)
    (D' := D) (by omega) (by omega)
  nonzero := E.nonzero
  dim := E.dim
  coll := fun i i' a hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.coll _ _ _ hne v hv
  func := fun i a a' hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.func _ _ _ (e.injective.ne hne) v hv
  total := fun i v hv => by
    rw [pullAction_ev]
    convert E.total i v hv using 3
    simp only [map_sub, map_sum, bind₁_X_right, map_one]
    rw [Equiv.sum_comp e (fun a => (X (i, a) : MvPolynomial (P × H) (ZMod p)))]

-- Legacy alternate theorem omitted from the endpoint-specific independent port.




























end TheoremP
