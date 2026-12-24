module

public import TheoremP.MobiusPrefix

@[expose] public section
/-! Prefix certification using the actual original index set. A set of n
ordered children requires at most n nonempty prefix tail hypotheses. -/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Graded.LocalGate
variable {m n p k D : ℕ} [Fact p.Prime] {σ ι : Type} [LinearOrder ι]
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {I : Finset ι}
  {F : ι → Fn p m n} {u : ι → Poly p σ}

def selector (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n)
    (i : ι) : Poly p σ :=
  unionPoly x k (upto I i) F - unionPoly x k (before I i) F

lemma selector_sum (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n) :
    ∑ i ∈ I, selector x k I F i = unionPoly x k I F := by
  simpa only [selector,union_empty,sub_zero] using
    telescoping I (fun J => unionPoly x k J F)

lemma selector_degree (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n)
    (i : ι) : (selector x k I F i).totalDegree ≤ mu p k :=
  deg_sub (union_degree _ _ _ _) (union_degree _ _ _ _)

lemma prefix_tails (ht : ∀ i ∈ I, Tails S x v k D (anyFn (upto I i) F))
    {J : Finset ι} (hj : J ⊆ I)
    (hl : ∀ i ∈ J, ∀ j ∈ I, j ≤ i → j ∈ J) :
    Tails S x v k D (anyFn J F) := by
  rcases J.eq_empty_or_nonempty with rfl|h
  · intro T _ _ _ hn
    exfalso
    exact hn (by simp [wt,Switch.coeff,anyFn])
  · have hm := J.max'_mem h
    have eq : J = upto I (J.max' h) := by
      ext j
      rw [upto,mem_filter]
      exact ⟨fun he => ⟨hj he, J.le_max' j he⟩,fun he => hl _ hm _ he.1 he.2⟩
    exact eq.symm ▸ ht _ (hj hm)

omit [LinearOrder ι] in
lemma any_true {i : ι} (hi : i ∈ I) {M : Finset (E m n)} (hf : F i M = 1) :
    anyFn I F M = 1 := ite_eq_left ⟨i,hi,hf⟩

lemma any_step {i : ι} {M : Finset (E m n)} (hf : F i M = 0) :
    anyFn (upto I i) F M = anyFn (before I i) F M := by
  have he : (∃ j ∈ upto I i, F j M = 1) ↔ ∃ j ∈ before I i, F j M = 1 := by
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨hj,hle⟩ := mem_filter.mp hj
      have hn : j ≠ i := by rintro rfl; simp [hf] at h
      exact ⟨j,mem_filter.mpr ⟨hj,lt_of_le_of_ne hle hn⟩,h⟩
    · rintro ⟨j,hj,h⟩
      obtain ⟨hj,hlt⟩ := mem_filter.mp hj
      exact ⟨j,mem_filter.mpr ⟨hj,hlt.le⟩,h⟩
  simp only [anyFn, he]

/-- Supply the exact two equations to LocalGate.depth_two. -/
theorem EdgeMap.selector_equations (hx : EdgeMap S x)
    (hu : ∀ i ∈ I, u i = rename x (output k (F i)))
    (hb : ∀ i ∈ I, IsBit (F i))
    (ht : ∀ i ∈ I, Tails S x v k (2*mu p k) (F i))
    (hp : ∀ i ∈ I, Tails S x v k (2*mu p k) (anyFn (upto I i) F)) :
    (∀ i ∈ I, ZeroAt S v (4*mu p k) ((1-unionPoly x k I F)*u i)) ∧
    (∀ i ∈ I, ZeroAt S v (4*mu p k) (selector x k I F i*(1-u i))) := by
  constructor
  · intro i hi
    rw [hu i hi]
    exact hx.prefix_upper (hb i hi) (any_bit I F) (ht i hi)
      (prefix_tails hp (Subset.refl _) (fun _ _ _ hj _ => hj))
      (fun _ _ he => any_true hi he)
  · intro i hi
    rw [hu i hi]
    have he : Tails S x v k (2*mu p k) (anyFn (before I i) F) := by
      apply prefix_tails hp (filter_subset _ _)
      intro j hj l hl hle
      exact mem_filter.mpr ⟨hl,lt_of_le_of_lt hle (mem_filter.mp hj).2⟩
    exact hx.prefix_step (hb i hi) (any_bit _ F) (any_bit _ F) (ht i hi)
      (hp i hi) he (fun _ _ h => any_step h)

theorem EdgeMap.prefix_join (hx : EdgeMap S x)
    (hu : ∀ i ∈ I, u i = rename x (output k (F i)))
    (hb : ∀ i ∈ I, IsBit (F i))
    (ht : ∀ i ∈ I, Tails S x v k (2*mu p k) (F i))
    (hp : ∀ i ∈ I, Tails S x v k (2*mu p k) (anyFn (upto I i) F)) :
    JoinLaw S (4*mu p k) I u (unionPoly x k I F) v := by
  obtain ⟨up,sel⟩ := hx.selector_equations hu hb ht hp
  exact selectors (selector x k I F) (selector_sum _ _ _ _)
    (fun i _ => selector_degree _ _ _ _ i) up sel

/-- Direct specialization of LocalGate.depth_two to actual matching outputs
on the odd-negation side and an arbitrary valid positive-side approximation. -/
theorem EdgeMap.depth_two {a Δ : ℕ} {J : Type} {q : ι → Finset J}
    {w : Finset J} {P : Finset ι} {g : J → Poly p σ} {A : Poly p σ}
    (hx : EdgeMap S x)
    (hu : ∀ i ∈ I, u i = rename x (output k (F i)))
    (hb : ∀ i ∈ I, IsBit (F i))
    (ht : ∀ i ∈ I, Tails S x v k (2*mu p k) (F i))
    (hp : ∀ i ∈ I, Tails S x v k (2*mu p k) (anyFn (upto I i) F))
    (hw : w = P.biUnion q)
    (hsmall : ∀ i ∈ P, JoinLaw S (2*mu p k) (q i) g (u i) v)
    (hg : ∀ j ∈ w, (g j).totalDegree ≤ a)
    (ha : A.totalDegree ≤ a) (hA : JoinLaw S a w g A v)
    (ba : Boolean A) (fit : 8*mu p k+2*a ≤ Δ) :
    let Y := 1-(1-unionPoly x k I F)*(1-A)
    Y.totalDegree ≤ mu p k + a ∧ Boolean Y ∧ JoinLaw S Δ (I ∪ P) u Y v := by
  obtain ⟨up,sel⟩ := hx.selector_equations hu hb ht hp
  have he : (fun a b : ι => propDecidable (a = b)) =
      (fun a b : ι => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hz : I ∪ P = @Union.union (Finset ι) (@Finset.instUnion ι
      (fun a b => propDecidable (a = b))) I P := by rw [he]
  rw [hz]
  exact Graded.LocalGate.depth_two (selector x k I F) (selector_sum _ _ _ _)
    (fun i _ => selector_degree _ _ _ _ i) up sel hw hsmall hg ha
    (union_degree _ _ _ _) hA (union_bit _ _ _ _) ba fit

end TheoremP.Mobius
