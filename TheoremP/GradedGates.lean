module

public import TheoremP.GradedAssignment

@[expose] public section

/-!
A single polynomial table for a graded simulation. The construction extends
a partial solution in rank order. A local disjunction certificate consists
of the chosen coefficients, the child degree bound and the rank inequality.
-/

noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset

section
variable {p d : ℕ} {σ ι : Type}

/-- Solve a system of local constraints on an acyclic table. At a rank
threshold, all earlier values can be retained when new gates are added. -/
private theorem fillTable [Fintype ι] (G : Net p σ ι d)
    (P : ι → (ι → Poly p σ) → Poly p σ → Prop)
    (congr : ∀ i B B' v, (∀ j, (G.atGate i).child j → B j = B' j) →
      P i B v → P i B' v)
    (step : ∀ i B, (∀ j, (G.atGate i).child j → P j B (B j)) → ∃ v, P i B v) :
    ∃ B, ∀ i, P i B (B i) := by
  classical
  have partialTable (k : ℕ) : ∃ B, ∀ i, G.rank i < k → P i B (B i) := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun i h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      have next (i : ι) : ∃ v, (G.rank i < k → v = B i) ∧
          (G.rank i < k+1 → P i B v) := by
        by_cases h : G.rank i < k
        · exact ⟨B i, fun _ => rfl, fun _ => hB i h⟩
        by_cases hi : G.rank i < k+1
        · obtain ⟨v, hv⟩ := step i B fun j hj =>
            hB j ((G.before hj).trans_le (Nat.le_of_lt_succ hi))
          exact ⟨v, fun h' => (h h').elim, fun _ => hv⟩
        · exact ⟨B i, fun _ => rfl, fun h' => (hi h').elim⟩
      choose B' hB' using next
      refine ⟨B', fun i hi => congr i B B' _ ?_ ((hB' i).2 hi)⟩
      exact fun j hj => ((hB' j).1 ((G.before hj).trans_le (Nat.le_of_lt_succ hi))).symm
  obtain ⟨B, hB⟩ := partialTable (univ.sup G.rank + 1)
  exact ⟨B, fun i => hB i (Nat.lt_succ_of_le (Finset.le_sup (mem_univ i)))⟩

variable [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {W : Submodule (ZMod p) V}
  {t T Δ : ℕ}

/-- A local relation between a gate's value and the values of its children. -/
private def GateLaw (E : System p σ V) (W : Submodule (ZMod p) V) (t T Δ : ℕ)
    (B : ι → Poly p σ) (v : Poly p σ) : Gate p σ ι → Prop
  | .input x => v = X x
  | .extra _ => v = 0
  | .neg j => v = 1 - B j
  | .md a s => v = modPoly a s B
  | .dis s =>
    ∃ (a : ℕ) (c : Fin t → ↥s → ZMod p), rate p t * a ≤ Δ ∧
      (∀ j : ↥s, (ModFrege.sub B s j).totalDegree ≤ a) ∧
      v = 1 - approx (ModFrege.sub B s) c ∧
      4^t * gap W (E.Bad (ModFrege.sub B s) (1-v) (2*Δ)) ≤ T

private lemma gateLaw_transport {B B' : ι → Poly p σ} {v : Poly p σ} {g : Gate p σ ι}
    (agree : ∀ j, g.child j → B j = B' j) (h : GateLaw E W t T Δ B v g) :
    GateLaw E W t T Δ B' v g := by
  cases g with
  | input | extra => exact h
  | neg j => simpa only [GateLaw, agree j rfl] using h
  | md a s =>
    have hm : s.map B = s.map B' := Multiset.map_congr rfl agree
    simpa only [GateLaw, modPoly, hm] using h
  | dis s =>
    have hs : ModFrege.sub B s = ModFrege.sub B' s := funext fun j => agree _ j.property
    simpa only [GateLaw, hs] using h

end

/-- Choose one polynomial per gate in rank order. The same choice witnesses
the disjunction formula and its error bound, even for shared gates. -/
theorem makeAssignment {p d t T : ℕ} [Fact p.Prime] {σ V ι : Type}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype ι]
    {E : System p σ V} {W : Submodule (ZMod p) V}
    (G : Net p σ ι d) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (sh : ∀ {J : Type} [Fintype J] (g : J → Poly p σ) (a : ℕ),
      a ≤ budget p t (d-1) → (∀ j, (g j).totalDegree ≤ a) →
      rate p t * a ≤ budget p t d → Fintype.card J ≤ Fintype.card ι →
      ∃ c : Fin t → J → ZMod p, 4^t * gap W (E.Bad g (approx g c) (2*budget p t d)) ≤ T) :
    ∃ M : Assignment G t (budget p t d), ∀ i, 4^t * gap W (M.Test E i) ≤ T := by
  classical
  let P (i : ι) (B : ι → Poly p σ) (v : Poly p σ) : Prop :=
    v.totalDegree ≤ budget p t (G.depth i) ∧ Boolean v ∧
      GateLaw E W t T (budget p t d) B v (G.atGate i)
  have transfer : ∀ i B B' v, (∀ j, (G.atGate i).child j → B j = B' j) →
      P i B v → P i B' v :=
    fun _ _ _ _ h hv => ⟨hv.1, hv.2.1, gateLaw_transport h hv.2.2⟩
  have localStep : ∀ i B, (∀ j, (G.atGate i).child j → P j B (B j)) → ∃ v, P i B v := by
    intro i B hB
    unfold P at hB ⊢
    cases eq : G.atGate i with
    | input x =>
      refine ⟨X x, by rw [totalDegree_X]; exact budget_one ht _ _, ?_, rfl⟩
      intro y hy
      rw [eval_X]
      exact bit_iff.mp (hy x)
    | extra id => exact ⟨0, by simp, by simp [Boolean], rfl⟩
    | neg j =>
      have hj := hB j (by rw [eq]; exact rfl)
      exact ⟨1-B j, deg_neg (hj.1.trans (budget_mono ht p (G.lowerNeg eq))),
        bool_neg hj.2.1, rfl⟩
    | md a s =>
      have hdeg (j : ι) (hj : j ∈ s) : (B j).totalDegree ≤ under p t (G.depth i) :=
        (hB j (by rw [eq]; exact hj)).1.trans (budget_under ht p (G.lowerMod eq j hj))
      have hp : p-1 ≤ rate p t := Nat.le_mul_of_pos_left _ ht
      refine ⟨modPoly a s B, ?_, bool_factor _, rfl⟩
      exact (deg_mod a hdeg).trans ((Nat.mul_le_mul_right _ hp).trans (grow _ _ _))
    | dis s =>
      let g := ModFrege.sub B s
      let a := under p t (G.depth i)
      have hdeg (j : ↥s) : (g j).totalDegree ≤ a :=
        (hB j.val (by rw [eq]; exact j.property)).1.trans
          (budget_under ht p (G.lowerOr eq _ j.property))
      have ha : a ≤ budget p t (d-1) := by
        unfold a under
        split
        · exact Nat.zero_le _
        · have hdepth : G.depth i - 1 < d := by have := G.limit i; omega
          simpa only [under, ite_eq_right (show d ≠ 0 by omega)] using budget_under ht p hdepth
      have hrate := G.or_cost ht i
      have hcard : Fintype.card ↥s ≤ Fintype.card ι := by
        rw [Fintype.card_coe]
        exact card_le_univ _
      obtain ⟨c, hc⟩ := sh g a ha hdeg hrate hcard
      refine ⟨1-approx g c, deg_neg ((deg_approx c hdeg).trans (grow _ _ _)),
        ?_, a, c, hrate, hdeg, rfl, ?_⟩
      · unfold approx
        exact bool_neg (bool_prod fun _ _ => bool_factor _)
      · rw [sub_sub_cancel]
        exact hc
  obtain ⟨B,hB⟩ := fillTable G P transfer localStep
  have law (i : ι) := (hB i).2.2
  let M : Assignment G t (budget p t d) := {
    B := B
    deg := fun i => (hB i).1.trans (budget_mono ht p (G.limit i))
    bit := fun i => (hB i).2.1
    atom := by intro i x h; simpa only [h, GateLaw] using law i
    neg := by intro i j h; simpa only [h, GateLaw] using law i
    md := by intro i a s h; simpa only [h, GateLaw] using law i
    disj := by
      intro i s h
      have hi := law i
      rw [h, GateLaw] at hi
      obtain ⟨a,c,ha,hg,hv,-⟩ := hi
      exact ⟨a,c,ha,hg,hv⟩ }
  refine ⟨M, fun i => ?_⟩
  unfold Assignment.Test
  cases h : G.atGate i with
  | dis s =>
    have hi := law i
    rw [h, GateLaw] at hi
    obtain ⟨a,c,ha,hg,hv,hgap⟩ := hi
    exact hgap
  | input | extra | neg | md =>
    change 4^t * gap W ⊤ ≤ T
    unfold gap
    rw [inf_top_eq, Nat.sub_self, Nat.mul_zero]
    exact Nat.zero_le _
end TheoremP.Graded
