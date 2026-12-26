module

public import FregeSolution
public import FregePaperArithmetic
public import FregeOntoUpper
public import FregePaperAsymptoticMore

@[expose] public section

open Classical Finset
noncomputable section
namespace PublishedFrege
open ModFrege TheoremP
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Corollary 1.3, stronger form for any subfamily of the functional formula. -/
theorem functionalGrowingDepth (p : ℕ) [Fact p.Prime] (ε C : ℝ)
    (hε : 0 < ε) (hε' : ε < 1/6) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : CNF (Var N), F ⊆ FPHP N →
      ∀ l : ModTree.Script p (Var N), ModTree.Refutes F l →
      (ModTree.size l : ℝ) ≤ (N : ℝ)^C →
      (1/6-ε)*Real.log (N : ℝ)/Real.log (Real.log (N : ℝ)) < (ModTree.depth l : ℝ) := by
  obtain ⟨N₀,h⟩ := FregePaperArithmetic.largeDepthBound p (Fact.out : p.Prime).two_le ε C hε hε' hC
  refine ⟨N₀,?_⟩
  intro N hN F hF l ref hsize
  let d := max 2 (ModTree.depth l)
  have hd : 2 ≤ d := le_max_left _ _
  have hlim : ModTree.depth l ≤ d := le_max_right _ _
  have hS : 0 < ModTree.size l := by
    obtain ⟨pre,heq⟩ := ref.2
    have hm : (ModTree.Tree.dis [] : ModTree.Tree p (Var N)) ∈ l := by rw [heq]; simp
    exact lt_of_lt_of_le (by simp [ModTree.Tree.size] : 0<(ModTree.Tree.dis [] : ModTree.Tree p (Var N)).size)
      (ModTree.size_of_mem hm)
  have hFT : F ⊆ FPHPT (Fin (N+1)) (Fin N) := (TheoremP.Mobius.NetData.FPHP_eq N) ▸ hF
  have hfinite := writtenSurplus (B:=1) hd le_rfl hFT ref hlim
  simp only [Nat.sub_self,zero_mul,add_zero] at hfinite
  exact h N hN (ModTree.depth l) (ModTree.size l) hS hsize hfinite

/-- Corollary 8.2, with the p-adic valuation and roots from the published text. -/
theorem ontoLogLower {p d B N : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hB : 1 ≤ B) (hN : 1 ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) :
    min (((N : ℝ) / (2^59*(d+1)*p*B))^((↑(5*d-4) : ℝ)⁻¹))
        ((((p^(padicValNat p B) : ℕ) : ℝ) / (2^30*(d+1)))^((d : ℝ)⁻¹)) /
        (6*((p : ℝ)-1)) - 2 < Real.logb 2 (ModTree.size l) := by
  apply FregePaperArithmetic.ontoRootBound (Fact.out : p.Prime).two_le hd hB hN
    (TheoremP.Mobius.NetData.clog_le_logb _)
  intro r h₁ h₂
  exact directOnto hd hB h₁ h₂ hF l limit ref

/-- Theorem 1.2 additionally supplies a logarithmic bound for the count of distinct
canonical subtree names in the one-surplus case. -/
theorem forestLog {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / (A p d : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.forest l).card := by
  let S := (ModTree.forest l).card
  let t := 6*(Nat.clog 2 S+1)
  let e := 6*d-9
  have he : e ≠ 0 := by dsimp [e]; omega
  have hFT : F ⊆ FPHPT (Fin (N+1)) (Fin N) := (TheoremP.Mobius.NetData.FPHP_eq N) ▸ hF
  have h := forestSurplus (B:=1) hd le_rfl hFT ref limit
  have h' : N < A p d*t^e := by simpa [S,t,e] using h
  have haN : 0 < A p d := by
    change 0 < TheoremP.Mobius.Stage.writtenCoeff p d
    rw [TheoremP.Mobius.Stage.writtenCoeff_eq p d hd]
    exact TheoremP.Mobius.Stage.A9_pos p d (by positivity)
  have ha : 0 < (A p d : ℝ) := by exact_mod_cast haN
  have hx : (N:ℝ) / (A p d : ℝ) < (t:ℝ)^e := by
    rw [div_lt_iff₀ ha,mul_comm]
    exact_mod_cast h'
  have hreal : 0 < (e:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  have hr := Real.rpow_lt_rpow (by positivity : 0 ≤ (N:ℝ) / (A p d : ℝ)) hx
    (inv_pos.mpr hreal)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg t) he] at hr
  have ht : (t : ℝ) ≤ 6*(Real.logb 2 S+2) := by
    unfold t
    push_cast
    linarith [TheoremP.Mobius.NetData.clog_le_logb S]
  change ((N:ℝ)/(A p d : ℝ))^((e:ℝ)⁻¹)/6-2 < Real.logb 2 S
  linarith


private theorem rowsValid (m N : ℕ) :
    ∀ H ∈ FregeOntoUpper.rows m N, H.Nodup ∧ H.length ≤ N ∧
      FregeOntoUpper.totalClause H ∈ ontoFPHP (Fin m) (Fin N) ∧
      ∀ x ∈ H, ∀ y ∈ H, y ≠ x → FregeOntoUpper.pairClause x y ∈ ontoFPHP (Fin m) (Fin N) := by
  intro H hH
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hH
  refine ⟨?_,by simp,?_,?_⟩
  · exact (List.nodup_finRange N).map (by intro a b h; exact (Prod.mk.inj h).2)
  · simp only [ontoFPHP,GOnto,GFPHP,GPHP,Set.mem_union,Set.mem_setOf_eq,Finset.filter_true,true_and,and_true]
    refine Or.inl (Or.inl (Or.inl ⟨i,?_⟩))
    ext z
    simp [FregeOntoUpper.totalClause,posClause]
  · intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    have hab : a ≠ b := by
      intro h; subst b; exact hxy rfl
    simp only [ontoFPHP,GOnto,GFPHP,GPHP,Set.mem_union,Set.mem_setOf_eq,true_and,and_true]
    exact Or.inl (Or.inr ⟨i,a,b,hab,by ext z; simp [FregeOntoUpper.pairClause,negPairT]⟩)

private theorem colsValid (m N : ℕ) :
    ∀ H ∈ FregeOntoUpper.cols m N, H.Nodup ∧ H.length ≤ m ∧
      FregeOntoUpper.totalClause H ∈ ontoFPHP (Fin m) (Fin N) ∧
      ∀ x ∈ H, ∀ y ∈ H, y ≠ x → FregeOntoUpper.pairClause x y ∈ ontoFPHP (Fin m) (Fin N) := by
  intro H hH
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hH
  refine ⟨?_,by simp,?_,?_⟩
  · exact (List.nodup_finRange m).map (by intro i j h; exact (Prod.mk.inj h).1)
  · simp only [ontoFPHP,GOnto,GFPHP,GPHP,Set.mem_union,Set.mem_setOf_eq,Finset.filter_true,true_and,and_true]
    refine Or.inr ⟨a,?_⟩
    ext z
    simp [FregeOntoUpper.totalClause,posClause]
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    have hij : i ≠ j := by intro h; subst j; exact hxy rfl
    simp only [ontoFPHP,GOnto,GFPHP,GPHP,Set.mem_union,Set.mem_setOf_eq,true_and,and_true]
    exact Or.inl (Or.inl (Or.inr ⟨i,j,a,hij,by ext z; simp [FregeOntoUpper.pairClause,negPairT]⟩))

/-- Proposition 8.3, including an explicit numerical constant for the printed
big-O bound. The script is over the full functional onto formula and uses
only the published syntactic rules. -/
theorem ontoUpper {p N B : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (hB : 1 ≤ B) (hdiv : ¬ p ∣ B) :
    ∃ l : ModTree.Script p (Fin (N+B) × Fin N),
      ModTree.Refutes (ontoFPHP (Fin (N+B)) (Fin N)) l ∧
      ModTree.depth l ≤ 2 ∧ ModTree.size l ≤ 200*(N+B)^2*N^2*((N+B)+N) := by
  have hmod : (B : ZMod p) ≠ 0 := fun h => hdiv ((ZMod.natCast_eq_zero_iff B p).mp h)
  obtain ⟨l,hl,hd,hs⟩ := FregeOntoUpper.ontoCore (m:=N+B) (N:=N) (B:=B) rfl hN hB hmod
    (ontoFPHP (Fin (N+B)) (Fin N)) (rowsValid (N+B) N) (colsValid (N+B) N)
  exact ⟨l,hl,hd,hs.trans (FregeOntoUpper.ontoCostPoly (N+B) N (by omega) hN)⟩

#print axioms functionalGrowingDepth
#print axioms ontoLogLower
#print axioms forestLog
#print axioms ontoUpper


/-- Proposition 2.1 at the exact text parameters (K=2^162). The original
cutoff9 is the board count q times 2M, not a written-size surrogate. -/
theorem boardBound {p d r B N : ℕ} [Fact p.Prime] (hd : 2≤d) (_hB : 1≤B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l≤d)
    (hN : TheoremP.Mobius.Stage.cutoff9 r p d (2^162) B≤N)
    (hsmall : (ModTree.forest l).card≤2^r) : ¬ ModTree.Refutes F l := by
  intro ref
  obtain ⟨G,hG,_⟩ := ref.compile limit
  let k := TheoremP.Mobius.Stage.copies9 r p d B
  obtain ⟨hk,hB⟩ := TheoremP.Mobius.Stage.copies9_spec r p d B
  have hN' : k*(2*TheoremP.Mobius.Stage.d9m r p d (2^162)) ≤
      Fintype.card (Fin N) := by simpa [k,TheoremP.Mobius.Stage.cutoff9] using hN
  have hp : Fintype.card (Fin (N+B))≤Fintype.card (Fin N)+
      k*TheoremP.Mobius.Stage.d9b r p d := by
    simpa [k] using Nat.add_le_add_left hB N
  have hlarge := TheoremP.Mobius.Stage.causal_net (r:=r) (K:=2^162) hd le_rfl
    (Nat.pow_le_pow_right (by decide) (by decide)) G hk hN' hp hF hG
  exact (not_lt_of_ge (show Fintype.card ↥(ModTree.forest l)≤2^r by simpa using hsmall)) hlarge

abbrev codeCoeff (p d : ℕ) : ℕ := 2^89*(d+1)^2*p^2*(p-1)^(6*d-4)

/-- The B=1 direct bound for binary codes, with the printed exponent 1/(6d-4),
uniform in the arbitrary injective and heterogeneous row codes. -/
theorem codesLog {p d N : ℕ} [Fact p.Prime] (hd : 1≤d)
    {m : Fin (N+1) → ℕ} (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
    {F : CNF (TheoremP.Graded.CodeVar m)}
    (hF : F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c)
    (l : ModTree.Script p (TheoremP.Graded.CodeVar m)) (limit : ModTree.depth l≤d)
    (ref : ModTree.Refutes F l) :
    ((N:ℝ)/(codeCoeff p d:ℝ))^(((6*d-4:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  let S := ModTree.size l
  let r := Nat.clog 2 S
  let t := 6*(r+1)
  let e := 6*d-4
  have he : e ≠ 0 := by dsimp [e]; omega
  have hC : paperC p d r = codeCoeff p d*t^e := by
    unfold paperC paperR codeCoeff
    dsimp [t,e]
    rw [mul_pow]
    ring
  have hn : N < codeCoeff p d*t^e := by
    by_contra! h
    have hh : paperC p d r + (1-1)*(paperUnit p d r) ≤ N := by
      simpa [hC] using h
    exact (not_lt_of_ge (Nat.le_pow_clog (by decide:1<2) S))
      (directCodes (B:=1) hd le_rfl hh c hF l limit ref)
  have haN : 0<codeCoeff p d := by
    have hp : 0<p := (Fact.out : p.Prime).pos
    have hp' : 0<p-1 := by have h := (Fact.out : p.Prime).two_le; omega
    unfold codeCoeff
    positivity
  have ha : 0<(codeCoeff p d:ℝ) := by exact_mod_cast haN
  have hx : (N:ℝ)/(codeCoeff p d:ℝ) < (t:ℝ)^e := by
    rw [div_lt_iff₀ ha,mul_comm]
    exact_mod_cast hn
  have heR : 0<(e:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  have hr := Real.rpow_lt_rpow (by positivity : 0≤(N:ℝ)/(codeCoeff p d:ℝ)) hx (inv_pos.mpr heR)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg t) he] at hr
  have ht : (t:ℝ)≤6*(Real.logb 2 S+2) := by
    unfold t r
    push_cast
    linarith [TheoremP.Mobius.NetData.clog_le_logb S]
  change ((N:ℝ)/(codeCoeff p d:ℝ))^((e:ℝ)⁻¹)/6-2 < Real.logb 2 S
  linarith

theorem codesUniform (p d : ℕ) [Fact p.Prime] (hd : 1≤d) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (m : Fin (N+1)→ℕ) (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
        (F : CNF (TheoremP.Graded.CodeVar m)),
        F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c →
        ∀ l : ModTree.Script p (TheoremP.Graded.CodeVar m), ModTree.Refutes F l →
          ModTree.depth l≤d →
          (2:ℝ)^(c₀*(N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹))<(ModTree.size l:ℝ) := by
  let e := 6*d-4
  have he : 0<e := by dsimp [e]; omega
  have ha : 0<codeCoeff p d := by
    have hp : 0<p := (Fact.out:p.Prime).pos
    have hp' : 0<p-1 := by have hh := (Fact.out:p.Prime).two_le; omega
    unfold codeCoeff
    positivity
  refine ⟨(12*(codeCoeff p d:ℝ)^((e:ℝ)⁻¹))⁻¹,by positivity,codeCoeff p d*24^e,?_⟩
  intro N hN m c F hF l ref limit
  exact TheoremP.Mobius.Stage.written_size_conversion ha he hN (codesLog hd c hF l limit ref)

theorem ontoUpperOne {p N : ℕ} [Fact p.Prime] (hN : 1≤N) :
    ∃ l : ModTree.Script p (Fin (N+1) × Fin N),
      ModTree.Refutes (ontoFPHP (Fin (N+1)) (Fin N)) l ∧
      ModTree.depth l≤2 ∧ ModTree.size l≤2400*N^5 := by
  have hdiv : ¬ p ∣ 1 := by
    rw [Nat.dvd_one]
    exact (Fact.out:p.Prime).ne_one
  obtain ⟨l,hl,hd,hs⟩ := ontoUpper (B:=1) hN le_rfl hdiv
  refine ⟨l,hl,hd,hs.trans ?_⟩
  calc
    _ ≤ 200*(2*N)^2*N^2*(3*N) := by
      gcongr <;> omega
    _ = _ := by ring

#print axioms boardBound
#print axioms codesLog
#print axioms codesUniform
#print axioms ontoUpperOne


/-- The explicitly printed minimum of the two surplus roots. -/
theorem surplusLogMin {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B)
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    min (((N:ℝ)/(2*(A p d:ℝ)))^(((6*d-9:ℕ):ℝ)⁻¹))
      (((N:ℝ)/(2*(U p d:ℝ)*((B-1:ℕ):ℝ)))^(((5*d-8:ℕ):ℝ)⁻¹))/6-2 <
      Real.logb 2 (ModTree.size l) := by
  have hp₀:0<p := (Fact.out:p.Prime).pos
  have hp:0<p-1:=by have hh:=(Fact.out:p.Prime).two_le; omega
  have ha:0<A p d:=by unfold A; positivity
  have hu:0<U p d:=by unfold U; positivity
  exact FregePaperArithmetic.surplusMinLog (A p d) (U p d) B N (ModTree.size l)
    (6*d-9) (5*d-8) ha hu hB (by omega) (by omega)
    (writtenSurplus hd (by omega) hF ref limit)

/-- Exact constant form of the one-surplus exponent persistence. -/
theorem surplusPersistent {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B) (hN:1≤N)
    (K:ℝ) (hK:0<K) (hSurplus:((B-1:ℕ):ℝ)≤(K*(N:ℝ)^(((d-1:ℕ):ℝ)/((6*d-9:ℕ):ℝ))))
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    (min ((2*(A p d:ℝ))^(((6*d-9:ℕ):ℝ)⁻¹))⁻¹
        ((2*(U p d:ℝ)*K)^(((5*d-8:ℕ):ℝ)⁻¹))⁻¹) *
      (N:ℝ)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  have hp₀:0<p := (Fact.out:p.Prime).pos
  have hp:0<p-1:=by have hh:=(Fact.out:p.Prime).two_le; omega
  have haN : 0<A p d := by unfold A; positivity
  have huN : 0<U p d := by unfold U; positivity
  have ha:0<(A p d:ℝ):=by exact_mod_cast haN
  have hu:0<(U p d:ℝ):=by exact_mod_cast huN
  have hBpos:0<((B-1:ℕ):ℝ):=by exact_mod_cast (show 0<B-1 by omega)
  have heq : (((6*d-9:ℕ):ℝ)-((5*d-8:ℕ):ℝ))=((d-1:ℕ):ℝ) := by
    have h:5*d-8+(d-1)=6*d-9:=by omega
    have hh : ((5*d-8:ℕ):ℝ)+((d-1:ℕ):ℝ)=((6*d-9:ℕ):ℝ):=by exact_mod_cast h
    linarith
  have h := FregePaperArithmetic.surplusExponentPersistent N (A p d) (U p d)
    ((B-1:ℕ):ℝ) K (6*d-9) (5*d-8) (by exact_mod_cast hN)
      ha hu hBpos hK (by omega) (by omega) (by omega) (by rwa [heq])
  linarith [surplusLogMin hd hB hF ref limit]

theorem surplusSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:2≤d)
    (B:ℕ→ℕ) (hBp:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-8)/(N:ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)),
      F⊆FPHPT (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  have hp₀:0<p := (Fact.out:p.Prime).pos
  have hp:0<p-1:=by have hh:=(Fact.out:p.Prime).two_le; omega
  have ha:0<A p d:=by unfold A; positivity
  have hu:0<U p d:=by unfold U; positivity
  obtain ⟨N₀,h⟩:=FregePaperArithmetic.surplusSuperpolyArithmetic
    (A p d) (U p d) (6*d-9) (5*d-8) ha hu (by omega) (by omega) B C hC hB
  refine ⟨N₀,?_⟩
  intro N hN F hF l ref limit
  have hS:0<ModTree.size l:=by
    obtain ⟨pre,he⟩:=ref.2
    have hmem:(ModTree.Tree.dis []:ModTree.Tree p (Fin (N+B N)×Fin N))∈l:=by rw [he]; simp
    exact lt_of_lt_of_le (by simp [ModTree.Tree.size] : 0<(ModTree.Tree.dis []:ModTree.Tree p (Fin (N+B N)×Fin N)).size)
      (ModTree.size_of_mem hmem)
  exact h N hN (ModTree.size l) hS (writtenSurplus hd (hBp N) hF ref limit)

/-- Uniform finite version of the paper's varying-prime claim. -/
theorem varyingPrimeLog {p d N:ℕ} [Fact p.Prime] (hd:2≤d) (hN:1≤N)
    (θ:ℝ) (hpN:(p:ℝ)≤(N:ℝ)^θ)
    {F:CNF (Var N)} (hF:F⊆FPHP N) {l:ModTree.Script p (Var N)}
    (ref:ModTree.Refutes F l) (limit:ModTree.depth l≤d) :
    (N:ℝ)^((1-((6*d-2:ℕ):ℝ)*θ)/((6*d-9:ℕ):ℝ))/
      (2^492*((d:ℝ)+1)^2)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 <
      Real.logb 2 (ModTree.size l) := by
  have h := FregePaperArithmetic.primeVaryingRoot p d N θ (Fact.out:p.Prime).two_le hd hN hpN
  exact (by dsimp [FregePaperArithmetic.coefficient,A] at h; linarith [functionalLog hd hF ref limit])

/-- Superpolynomial size criterion following Corollary 8.2. -/
theorem ontoSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:1≤d)
    (B:ℕ→ℕ) (hBpos:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-4)/(N:ℝ))
      Filter.atTop (nhds 0))
    (hV:Filter.Tendsto (fun N:ℕ=>Real.log (N:ℝ)^d/((p^(padicValNat p (B N)):ℕ):ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)), F⊆ontoFPHP (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  let V (N:ℕ):ℕ:=p^(padicValNat p (B N))
  let C₁:ℕ:=2^59*(d+1)*p*(p-1)^(5*d-4)
  let C₂:ℕ:=2^30*(d+1)*(p-1)^d
  have hp₀:0<p := (Fact.out:p.Prime).pos
  have hp:0<p-1:=by have h:=(Fact.out:p.Prime).two_le; omega
  have hC₁:0<C₁:=by dsimp[C₁]; positivity
  have hC₂:0<C₂:=by dsimp[C₂]; positivity
  have hVp:∀ᶠ N:ℕ in Filter.atTop,0<V N:=Filter.Eventually.of_forall (fun N=>pow_pos (Fact.out:p.Prime).pos _)
  obtain ⟨N₀,h⟩:=FregePaperArithmetic.ontoSuperpolyArithmetic C₁ C₂ (5*d-4) d
    hC₁ hC₂ (by omega) (by omega) B V C hC hVp hB hV
  refine ⟨N₀,?_⟩
  intro N hN F hF l ref limit
  by_contra! hs
  have hS:0<ModTree.size l:=by
    obtain ⟨pre,he⟩:=ref.2
    have hm:(ModTree.Tree.dis []:ModTree.Tree p (Fin (N+B N)×Fin N))∈l:=by rw [he]; simp
    exact lt_of_lt_of_le (by simp [ModTree.Tree.size] : 0<(ModTree.Tree.dis []:ModTree.Tree p (Fin (N+B N)×Fin N)).size)
      (ModTree.size_of_mem hm)
  let r:=Nat.clog 2 (ModTree.size l)
  obtain ⟨h1,h2⟩:=h N hN (ModTree.size l) hS hs
  have h1':B N*paperUnit p d r≤N:=by
    unfold paperUnit paperR
    rw [mul_pow]
    dsimp [C₁,r] at h1
    convert h1 using 1 <;> ring
  have h2':2^30*(d+1)*(paperR p r)^d≤p^(padicValNat p (B N)):=by
    unfold paperR
    rw [mul_pow]
    dsimp [C₂,r,V] at h2
    convert h2 using 1 <;> ring
  exact (not_lt_of_ge (Nat.le_pow_clog (by decide:1<2) (ModTree.size l)))
    (directOnto hd (hBpos N) h1' h2' hF l limit ref)

#print axioms surplusLogMin
#print axioms surplusPersistent
#print axioms surplusSuperpolynomial
#print axioms varyingPrimeLog
#print axioms ontoSuperpolynomial


abbrev ontoExampleB (p d N : ℕ) : ℕ :=
  p^⌊((d:ℝ)/((6*d-4:ℕ):ℝ))*Real.logb (p:ℝ) (N:ℝ)⌋₊

/-- The explicit prime-power-surplus example following Corollary 8.2,
with the common exponent 1/(6d-4). -/
theorem ontoPowerExample {p d N:ℕ} [Fact p.Prime] (hd:1≤d) (hN:1≤N)
    {F:CNF (Fin (N+ontoExampleB p d N)×Fin N)}
    (hF:F⊆ontoFPHP (Fin (N+ontoExampleB p d N)) (Fin N))
    (l:ModTree.Script p (Fin (N+ontoExampleB p d N)×Fin N)) (limit:ModTree.depth l≤d)
    (ref:ModTree.Refutes F l) :
    min ((2^59*((d:ℝ)+1)*p)^(((5*d-4:ℕ):ℝ)⁻¹))⁻¹
        ((2^30*((d:ℝ)+1)*p)^((d:ℝ)⁻¹))⁻¹ *
      (N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹)/(6*((p:ℝ)-1))-2 <
      Real.logb 2 (ModTree.size l) := by
  let B := ontoExampleB p d N
  let e:=6*d-4
  let f:=5*d-4
  let a:ℝ:=(d:ℝ)/(e:ℝ)
  let C₁:ℝ:=2^59*((d:ℝ)+1)*p
  let C₂:ℝ:=2^30*((d:ℝ)+1)
  have he:0<e:=by dsimp[e]; omega
  have hf:0<f:=by dsimp[f]; omega
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hfR:0<(f:ℝ):=by exact_mod_cast hf
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hpR:1<(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_lt
  have hNpos:0<(N:ℝ):=by exact_mod_cast hN
  have hB:0<B:=by unfold B ontoExampleB; exact pow_pos (Fact.out:p.Prime).pos _
  have hBR:0<(B:ℝ):=by exact_mod_cast hB
  have ha:0≤a:=by dsimp[a]; positivity
  have hC₁:0<C₁:=by dsimp[C₁]; positivity
  have hC₂:0<C₂:=by dsimp[C₂]; positivity
  have hBounds : (N:ℝ)^a/(p:ℝ)<(B:ℝ) ∧ (B:ℝ)≤(N:ℝ)^a :=
    FregePaperArithmetic.primePowerChoice p N a (Fact.out:p.Prime).two_le hN ha
  have hval : p^(padicValNat p B)=B := by
    unfold B ontoExampleB
    rw [padicValNat.prime_pow]
  have heq : (1-a)/(f:ℝ)=(e:ℝ)⁻¹ := by
    dsimp [a]
    have h: (e:ℝ)-(d:ℝ)=(f:ℝ) := by
      have hnat : e=d+f := by dsimp[e,f]; omega
      have hr : (e:ℝ)=(d:ℝ)+(f:ℝ) := by exact_mod_cast hnat
      linarith
    field_simp
    linarith
  have heq2 : a/(d:ℝ)=(e:ℝ)⁻¹ := by
    dsimp [a]
    field_simp [ne_of_gt hdR,ne_of_gt heR] <;> ring
  have h1 := FregePaperArithmetic.scaledRootLower N (C₁*B) C₁ a f hNpos
    (by positivity) hC₁ hf (mul_le_mul_of_nonneg_left hBounds.2 hC₁.le)
  rw [heq] at h1
  have h2base : ((N:ℝ)^a)/((p:ℝ)*C₂)≤(B:ℝ)/C₂ := by
    calc
      _ = ((N:ℝ)^a/(p:ℝ))/C₂ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hBounds.1.le hC₂.le
  have h2 := Real.rpow_le_rpow (by positivity : 0≤((N:ℝ)^a)/((p:ℝ)*C₂)) h2base
    (show 0≤(d:ℝ)⁻¹ by positivity)
  rw [Real.div_rpow (by positivity) (by positivity),←Real.rpow_mul (Nat.cast_nonneg N),
    ←div_eq_mul_inv,heq2,mul_comm (p:ℝ) C₂] at h2
  let c₀:=min (C₁^((f:ℝ)⁻¹))⁻¹ ((C₂*(p:ℝ))^((d:ℝ)⁻¹))⁻¹
  have hmin:c₀*(N:ℝ)^((e:ℝ)⁻¹)≤
      min (((N:ℝ)/(C₁*B))^((f:ℝ)⁻¹)) (((B:ℝ)/C₂)^((d:ℝ)⁻¹)) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by simpa [div_eq_mul_inv,mul_comm] using h1)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (by simpa [div_eq_mul_inv,mul_comm] using h2)
  have hlog:=ontoLogLower hd (show 1≤B by omega) hN hF l limit ref
  rw [hval] at hlog
  change min (((N:ℝ)/(C₁*B))^((f:ℝ)⁻¹)) (((B:ℝ)/C₂)^((d:ℝ)⁻¹)) /
    (6*((p:ℝ)-1))-2<Real.logb 2 (ModTree.size l) at hlog
  have hdiv := div_le_div_of_nonneg_right hmin (show 0≤6*((p:ℝ)-1) by positivity)
  change c₀*(N:ℝ)^((e:ℝ)⁻¹)/(6*((p:ℝ)-1))-2<Real.logb 2 (ModTree.size l)
  linarith

#print axioms ontoPowerExample

end PublishedFrege

