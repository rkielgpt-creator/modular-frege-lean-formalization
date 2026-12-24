module

public import TheoremP.LocalBudget

@[expose] public section
/-! Completing an assignment from its first levels. The low region is fixed
once on the canonical table. No rewriting, depth inflation, or replication
of a proof line is used. -/
noncomputable section
namespace TheoremP.Graded.LocalGate
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p d t η Δ H κ D r T : ℕ} {σ ι : Type}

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
  {E : System p σ V} {W S : Submodule (ZMod p) V}

def Law (E : System p σ V) (W S : Submodule (ZMod p) V) (t T Δ : ℕ)
    (B : ι → Poly p σ) (v : Poly p σ) : Gate p σ ι → Prop
  | .input x => v = X x
  | .extra _ => v = 0
  | .neg j => v = 1 - B j
  | .md a s => v = modPoly a s B
  | .dis s => ∃ C, (∀ x ∈ S, x ∈ C → JoinLaw E Δ s B v x) ∧ 4^t * gap W C ≤ T

private lemma transport {B B' : ι → Poly p σ} {v : Poly p σ} {g : Gate p σ ι}
    (agree : ∀ j, g.child j → B j = B' j) (h : Law E W S t T Δ B v g) :
    Law E W S t T Δ B' v g := by
  cases g with
  | input | extra => exact h
  | neg j => simpa only [Law, agree j rfl] using h
  | md a s =>
    have hm : s.map B = s.map B' := Multiset.map_congr rfl agree
    simpa only [Law, modPoly, hm] using h
  | dis s =>
    obtain ⟨C,hC,hgap⟩ := h
    refine ⟨C,?_,hgap⟩
    intro x hx hv
    have h' := hC x hx hv
    refine ⟨?_,?_⟩
    · intro i hi
      rw [← agree i hi]
      exact h'.upper i hi
    · intro r z hz hk
      apply h'.least r z hz
      intro i hi
      rw [agree i hi]
      exact hk i hi

lemma JoinLaw.weaken {a : ℕ} {x : V} {s : Finset ι} {B : ι → Poly p σ} {v : Poly p σ}
    (h : JoinLaw E a s B v x) (ha : a ≤ Δ) : JoinLaw E Δ s B v x :=
  ⟨fun i hi => (h.upper i hi).up (by omega),
   fun r z hz hk => (h.least r z hz hk).up (by omega)⟩

omit [Fact p.Prime] in
lemma small_child (G : Net p σ ι d) {i j : ι} (h : (G.atGate i).child j) :
    G.depth j ≤ G.depth i := by
  cases eq : G.atGate i <;> rw [eq,Gate.child] at h
  · contradiction
  · contradiction
  · subst j; exact G.lowerNeg eq
  · exact (G.lowerOr eq _ h).le
  · exact (G.lowerMod eq _ h).le

variable [FiniteDimensional (ZMod p) V] [Fintype ι] {Z : Submodule (ZMod p) V}

def limitCost (r w κ : ℕ) := 2*3^(6*(r+1))*w + 4^(6*(r+1))*(100*(2^r+1)^4*κ)

def Low (G : Net p σ ι d) (E : System p σ V) (W S : Submodule (ZMod p) V)
    (t T Δ ℓ a : ℕ) (A : ι → Poly p σ) :=
  ∀ i, G.depth i ≤ ℓ → (A i).totalDegree ≤ a ∧ Boolean (A i) ∧
    Law E W S t T Δ A (A i) (G.atGate i)

/-- Any certified initial segment extends to a full assignment. -/
theorem complete (G : Net p σ ι d) {ℓ a : ℕ}
    (hs : Fintype.card ι ≤ 2^r)
    (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (ht : t = 6*(r+1)) (hT : T = limitCost r (finrank (ZMod p) W) κ)
    (hD : 16*Δ ≤ D) (hη : η ≤ Δ)
    (scale : ℕ → ℕ) (mono : Monotone scale) (pos : ∀ j, 1 ≤ scale j)
    (fit : scale d ≤ Δ) (base : ∀ j, j ≤ ℓ → a ≤ scale j)
    (step : ∀ j, ℓ < j → j ≤ d →
      scale (j-1) ≤ η ∧ rate p t * scale (j-1) ≤ scale j)
    (A : ι → Poly p σ) (low : Low G E W S t T Δ ℓ a A) :
    ∃ M : Table G E Δ, M.Shared = S ∧ ∀ i, 4^t * gap W (M.Test i) ≤ T := by
  classical
  have ht1 : 1 ≤ t := by omega
  let P (i : ι) (B : ι → Poly p σ) (v : Poly p σ) :=
    v.totalDegree ≤ scale (G.depth i) ∧ Boolean v ∧
      (G.depth i ≤ ℓ → v = A i) ∧ Law E W S t T Δ B v (G.atGate i)
  have cong : ∀ i B B' v, (∀ j, (G.atGate i).child j → B j = B' j) →
      P i B v → P i B' v :=
    fun _ _ _ _ h hv => ⟨hv.1,hv.2.1,hv.2.2.1,transport h hv.2.2.2⟩
  have extend : ∀ i B, (∀ j, (G.atGate i).child j → P j B (B j)) → ∃ v, P i B v := by
    intro i B hB
    by_cases hl : G.depth i ≤ ℓ
    · obtain ⟨hd,hb,law⟩ := low i hl
      refine ⟨A i,hd.trans (base _ hl),hb,fun _ => rfl,transport ?_ law⟩
      exact fun j hj => ((hB j hj).2.2.1 ((small_child G hj).trans hl)).symm
    obtain ⟨ha,hr⟩ := step _ (by omega) (G.limit i)
    have hi := (mono (G.limit i)).trans fit
    unfold P
    cases eq : G.atGate i with
    | input x =>
      refine ⟨X x,by rw [totalDegree_X]; exact pos _,?_,fun h => (hl h).elim,rfl⟩
      intro y hy
      rw [eval_X]
      exact bit_iff.mp (hy x)
    | extra id => exact ⟨0,by simp,by simp [Boolean],fun h => (hl h).elim,rfl⟩
    | neg j =>
      have hj := hB j (by rw [eq]; exact rfl)
      exact ⟨1-B j,deg_neg (hj.1.trans (mono (G.lowerNeg eq))),bool_neg hj.2.1,
        fun h => (hl h).elim,rfl⟩
    | md z s =>
      have hg (j : ι) (hj : j ∈ s) : (B j).totalDegree ≤ scale (G.depth i-1) :=
        (hB j (by rw [eq]; exact hj)).1.trans (mono (Nat.le_sub_one_of_lt (G.lowerMod eq _ hj)))
      have hp : p-1 ≤ rate p t := Nat.le_mul_of_pos_left _ ht1
      exact ⟨modPoly z s B,(deg_mod z hg).trans ((Nat.mul_le_mul_right _ hp).trans hr),
        bool_factor _,fun h => (hl h).elim,rfl⟩
    | dis s =>
      have hg (j : ι) (hj : j ∈ s) : (B j).totalDegree ≤ scale (G.depth i-1) :=
        (hB j (by rw [eq]; exact hj)).1.trans (mono (Nat.le_sub_one_of_lt (G.lowerOr eq _ hj)))
      obtain ⟨x,C,hx,bit,law,hcost⟩ := ordinary hc win ha hg ht1 hr (by unfold rate at hr; omega)
      refine ⟨x,hx,bit,fun h => (hl h).elim,C,fun v _ hv => (law v hv).weaken hi,
        hcost.trans ?_⟩
      have hcard := (card_le_univ s).trans hs
      rw [hT,limitCost,← ht]
      have hpow : (s.card+1)^3 ≤ (2^r+1)^4 :=
        (Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 3).trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      gcongr
  obtain ⟨B,hB⟩ := fillTable G P cong extend
  have law (i : ι) := (hB i).2.2.2
  have chooseTest (i : ι) : ∃ C,
      (∀ s, G.atGate i = .dis s → ∀ x ∈ S, x ∈ C → JoinLaw E Δ s B (B i) x) ∧
      4^t * gap W C ≤ T := by
    have hi := law i
    cases h : G.atGate i with
    | dis s =>
      rw [h, Law] at hi
      obtain ⟨C,hC,he⟩ := hi
      exact ⟨C,by rintro s' h'; cases h'; exact hC, he⟩
    | _ =>
      refine ⟨⊤, (by intro s he; cases he), ?_⟩
      rw [gap,inf_top_eq,Nat.sub_self,Nat.mul_zero]
      exact Nat.zero_le _
  choose C hC hgap using chooseTest
  exact ⟨{ B := B
           Test := C
           Shared := S
           deg := fun i => (hB i).1.trans ((mono (G.limit i)).trans fit)
           bit := fun i => (hB i).2.1
           atom := by intro i x h; simpa only [h, Law] using law i
           neg := by intro i j h; simpa only [h, Law] using law i
           md := by intro i a s h; simpa only [h, Law] using law i
           disj := fun {i s} => hC i s }, rfl,hgap⟩

end TheoremP.Graded.LocalGate
