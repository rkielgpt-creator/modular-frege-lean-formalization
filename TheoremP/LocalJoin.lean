module

public import TheoremP.LocalGate

@[expose] public section
/-! Bottom two levels of the restriction simulation.
All the laws below hold at a single chosen vector. In particular, being a
least upper bound on arbitrary vectors is *not* an assumption. -/
noncomputable section
namespace TheoremP.Graded.LocalGate
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p a b Δ μ : ℕ} [Fact p.Prime] {σ V ι J : Type}
  [AddCommGroup V] [Module (ZMod p) V]
  {E : System p σ V} {v : V} {s u : Finset ι} {B : ι → Poly p σ}
  {A U : Poly p σ}

/-- Prefix differences need not be positive or disjoint. -/
theorem selectors (c : ι → Poly p σ)
    (sum : (∑ i ∈ s, c i) = U)
    (deg : ∀ i ∈ s, (c i).totalDegree ≤ μ)
    (up : ∀ i ∈ s, ZeroAt E v (4*μ) ((1-U)*B i))
    (sel : ∀ i ∈ s, ZeroAt E v (4*μ) (c i*(1-B i))) :
    JoinLaw E (4*μ) s B U v := by
  refine ⟨fun i hi => (up i hi).up (by omega),?_⟩
  intro r z hz h
  rw [← sum,Finset.mul_sum]
  apply ZeroAt.sum
  intro i hi
  have hx := (h i hi).right (deg i hi) (j:=r+4*μ) (by omega)
  have hy := (sel i hi).left hz (j:=r+4*μ) (by omega)
  convert hx.add hy using 1
  ring

/-- Replace a family of positive disjunctions by the union of their children.
Use the small-cost bottom laws in both directions. Singleton lists handle
the unchanged terms and the empty list is allowed. -/
theorem flatten {f : J → Poly p σ} {w : Finset J} {q : ι → Finset J}
    (hw : w = s.biUnion q)
    (hsmall : ∀ i ∈ s, JoinLaw E b (q i) f (B i) v)
    (hf : ∀ j ∈ w, (f j).totalDegree ≤ a)
    (ha : A.totalDegree ≤ a)
    (hA : JoinLaw E a w f A v) :
    JoinLaw E (2*a+2*b) s B A v := by
  refine ⟨?_,?_⟩
  · intro i hi
    apply ((hsmall i hi).least (2*a) (1-A) ((deg_neg ha).trans (by omega)) ?_).up (by omega)
    intro j hj
    exact hA.upper j (by rw [hw]; exact mem_biUnion.mpr ⟨i,hi,hj⟩)
  · intro r z hz h
    apply (hA.least (r+2*b+a) z (hz.trans (by omega)) ?_).up (by omega)
    intro j hj
    obtain ⟨i,hi,hj'⟩ := mem_biUnion.mp (hw ▸ hj : j ∈ s.biUnion q)
    have hx := (h i hi).right (hf j hj) (j:=r+2*b+a) (by omega)
    have hy := ((hsmall i hi).upper j hj').left hz (j:=r+2*b+a) (by omega)
    convert hx.add hy using 1
    ring

theorem fuse (hu : U.totalDegree ≤ a) (ha : A.totalDegree ≤ b)
    (hU : JoinLaw E a s B U v) (hA : JoinLaw E b u B A v)
    (fit : a+b ≤ Δ) :
    JoinLaw E Δ (s ∪ u) B (1-(1-U)*(1-A)) v := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [sub_sub_cancel]
    rcases mem_union.mp hi with hi|hi
    · rw [mul_right_comm]
      exact (hU.upper i hi).right (deg_neg ha) (by omega)
    · rw [mul_assoc]
      exact (hA.upper i hi).left (deg_neg hu) (by omega)
  · intro r z hz h
    have hx := (hU.least r z hz fun i hi => h i (mem_union_left _ hi)).up (j:=r+Δ) (by omega)
    have hy := (hA.least r z hz fun i hi => h i (mem_union_right _ hi)).right
      (deg_neg hu) (j:=r+Δ) (by omega)
    convert hx.add hy using 1
    ring

theorem singleton (i : ι) (hb : Boolean (B i)) : JoinLaw E b {i} B (B i) v := by
  refine ⟨?_, fun r z _ h => (h i (mem_singleton_self _)).up (by omega)⟩
  intro j hj
  rw [mem_singleton.mp hj]
  apply ZeroAt.cube
  intro x hx
  rcases hb x hx with he|he <;> simp [he]

/-- A single law for the unmodified child set. The family q lists the
flattened inputs on the positive side, and c is the selector certificate
on the negative side. -/
theorem depth_two {f : J → Poly p σ} {w : Finset J} {q : ι → Finset J}
    (c : ι → Poly p σ)
    (sum : (∑ i ∈ s, c i) = U)
    (deg : ∀ i ∈ s, (c i).totalDegree ≤ μ)
    (up : ∀ i ∈ s, ZeroAt E v (4*μ) ((1-U)*B i))
    (sel : ∀ i ∈ s, ZeroAt E v (4*μ) (c i*(1-B i)))
    (hw : w = u.biUnion q)
    (hsmall : ∀ i ∈ u, JoinLaw E (2*μ) (q i) f (B i) v)
    (hf : ∀ j ∈ w, (f j).totalDegree ≤ a)
    (ha : A.totalDegree ≤ a) (hu : U.totalDegree ≤ μ)
    (hA : JoinLaw E a w f A v)
    (bu : Boolean U) (ba : Boolean A) (fit : 8*μ+2*a ≤ Δ) :
    let X := 1-(1-U)*(1-A)
    X.totalDegree ≤ μ+a ∧ Boolean X ∧ JoinLaw E Δ (s ∪ u) B X v := by
  refine ⟨deg_neg (deg_mul (deg_neg hu) (deg_neg ha)),bool_neg ?_,
    fuse (hu.trans (by omega)) (ha.trans (by omega))
      (selectors c sum deg up sel) (flatten hw hsmall hf ha hA) (by omega)⟩
  intro x hx
  rw [map_mul]
  rcases bool_neg bu x hx with e|e
  · rw [e,zero_mul]; exact Or.inl rfl
  · rw [e,one_mul]; exact bool_neg ba x hx

end TheoremP.Graded.LocalGate
