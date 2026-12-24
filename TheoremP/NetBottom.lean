module

public import TheoremP.NetNames

@[expose] public section
/-! A gate-name-level interface for the two restrictions of Common.from_initial.
The alphabet may include variables outside the surviving board. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded Graded.LocalGate Matching
variable {p d a c m l n b k : ℕ} {σ ι : Type} (G : Net p σ ι d)

/-- None represents an already true literal, some ∅ an already false literal. -/
abbrev Mark (a c : ℕ) := Option (Finset (E a c))
def fixed (b : Bool) : Mark a c := if b then none else some ∅

variable (g : σ → Bool → Mark a c)
def mark (i : ι) : Mark a c :=
  match G.atGate (base G i) with
  | .input y => g y (sign G i)
  | .md z _ => fixed (if z = 0 then !(sign G i) else sign G i)
  | _ => fixed (sign G i)

def initial [Fintype ι] : Finset ι :=
  univ.filter (fun i => ∀ j ∈ children G i, (mark G g j).isSome = true)
def forbid (i : ι) : Finset (E a c) :=
  (children G i).biUnion (fun j => (mark G g j).getD ∅)

variable (τ : Restriction a c m l) (ρ : Restriction m l (n+b) n)
variable [Fact p.Prime] {S : System p σ (Common.Space p n b)} {x : E (n+b) n → σ}

def Survives (u : Mark a c) :=
  u.isSome = true ∧ Disjoint (τ.extend ρ.fixed) (u.getD ∅)

def Reads (S : System p σ (Common.Space p n b)) (x : E (n+b) n → σ)
    (z : Poly p σ) (u : Mark a c) :=
  (Survives τ ρ u → Literal S x z (ρ.residual (τ.residual (u.getD ∅)))) ∧
  (¬ Survives τ ρ u → S.ev z = 1)

lemma residual_empty {i j u v : ℕ} (r : Restriction i j u v) :
    r.residual ∅ = ∅ := by ext; simp [Restriction.residual]

lemma fixed_reads (q : Bool) :
    Reads τ ρ S x (if q then 1 else 0) (fixed q) := by
  cases q
  · simp only [Reads,Survives,fixed,Bool.false_eq_true,ite_false,Option.isSome_some,
      Option.getD_some,disjoint_empty_right,and_self,residual_empty]
    exact ⟨fun _ => .zero (map_zero _), fun h => (h trivial).elim⟩
  · simp [Reads,Survives,fixed]

lemma md_empty (z : ZMod p) (B : ι → Poly p σ) :
    modPoly z 0 B = if z = 0 then 1 else 0 := by
  have h := congrArg (C : ZMod p →+* Poly p σ) (indicator (-z))
  by_cases hz : z = 0 <;> simp [modPoly,hz] at h ⊢ <;> exact h

variable {G g τ ρ}
def Atoms (g : σ → Bool → Mark a c) (τ : Restriction a c m l)
    (ρ : Restriction m l (n+b) n) (S : System p σ (Common.Space p n b))
    (x : E (n+b) n → σ) :=
  ∀ y q, Reads τ ρ S x (flip q (X y)) (g y q)

/-- Depth zero can include nullary OR and MOD. -/
lemma zero_reads (h : Atoms g τ ρ S x) {B D : ι → Poly p σ} (v : Values G D B)
    (h0 : ∀ i, G.depth i = 0 → D i = 0) {i : ι} (hi : G.depth i = 0) :
    Reads τ ρ S x (B i) (mark G g i) := by
  have hs := stem_spec G i
  have hl : G.depth (base G i) = 0 := Nat.eq_zero_of_le_zero (hs.lower.trans hi.le)
  have he : B i = flip (sign G i) (B (base G i)) := hs.value B v.neg
  rw [he,mark]
  cases e : G.atGate (base G i) with
  | input y => rw [v.input e]; exact h y _
  | neg j => exact False.elim (hs.stop j e)
  | md z s =>
    have hz : s = 0 := Multiset.eq_zero_of_forall_notMem fun j hj => by
      have := G.lowerMod e j hj
      omega
    rw [v.md e,hz,md_empty]
    by_cases h' : z = 0 <;> cases hq : sign G i <;> simp only [h',flip,ite_true,
      ite_false,Bool.false_eq_true,Bool.not_false,Bool.not_true,sub_self,sub_zero] <;>
      exact fixed_reads τ ρ _
  | extra _ =>
    rw [v.extra e]
    simp only [flip,sub_zero]
    exact fixed_reads τ ρ _
  | dis s =>
    rw [v.dis e,h0 _ hl]
    simp only [flip,sub_zero]
    exact fixed_reads τ ρ _

variable [Fintype ι]
omit [Fact p.Prime] in
lemma survive_iff (i : ι) :
    i ∈ initial G g ∧ Disjoint (τ.extend ρ.fixed) (forbid G g i) ↔
      ∀ j ∈ children G i, Survives τ ρ (mark G g j) := by
  simp only [initial,mem_filter,mem_univ,true_and,forbid,disjoint_biUnion_right,
    Survives,forall_and]

omit [Fact p.Prime] [Fintype ι] in
lemma residual_union (i : ι) :
    ρ.residual (τ.residual (forbid G g i)) =
    (children G i).biUnion (fun j => ρ.residual (τ.residual ((mark G g j).getD ∅))) := by
  ext
  simp [Restriction.residual,forbid]

def Selected (G : Net p σ ι d) (g : σ → Bool → Mark a c)
    (τ : Restriction a c m l) (ρ : Restriction m l (n+b) n)
    (k : ℕ) (H : ι → Finset (Vtx (n+b) n)) (f : ι → Fn p (n+b) n) :=
  ∀ i, (i ∈ initial G g ∧ Disjoint (τ.extend ρ.fixed) (forbid G g i) ∧
     (H i).card < k ∧ f i = allowed p (H i) (ρ.residual (τ.residual (forbid G g i)))) ∨
    (¬(i ∈ initial G g ∧ Disjoint (τ.extend ρ.fixed) (forbid G g i)) ∧ f i = 0)

lemma bottom_zero : bottom x k (0 : Fn p (n+b) n) = 1 := by
  simp [bottom,output,trunc,wt,Switch.coeff,zero_pow (Nat.ne_of_gt (primePred p))]

theorem name_join {B D : ι → Poly p σ} (v : Values G D B)
    (h0 : ∀ i, G.depth i = 0 → D i = 0) (h : Atoms g τ ρ S x)
    {H : ι → Finset (Vtx (n+b) n)} {f : ι → Fn p (n+b) n}
    (sel : Selected G g τ ρ k H f) (bd : Board S x)
    {u : Common.Space p n b} (hu : u ∈ S.A 0) {i : ι} {s : Finset ι}
    (e : G.atGate i = .dis s) (hi : G.depth i ≤ 1)
    (tail : Tails S x u k (2*mu p k) (f i)) :
    JoinLaw S (2*mu p k) s B (bottom x k (f i)) u := by
  rw [← children_dis G e]
  have hr (j : ι) (hj : j ∈ children G i) :
      Reads τ ρ S x (B j) (mark G g j) := by
    rw [children_dis G e] at hj
    exact zero_reads h v h0 (by have := G.lowerOr e j hj; omega)
  rcases sel i with ⟨hi,hd,hk,hf⟩|⟨hh,hf⟩
  · have ht := (survive_iff i).mp ⟨hi,hd⟩
    exact bd.bottom_join hu (hf ▸ models_allowed _ _ _) hk
      (fun j hj => (hr j hj).1 (ht j hj)) (residual_union i)
      (tail.shrink (by omega)) (by omega)
  · rw [survive_iff] at hh
    push Not at hh
    obtain ⟨j,hj,hj'⟩ := hh
    rw [hf,bottom_zero]
    exact fixed_true_join hj ((hr j hj).2 hj')

end TheoremP.Mobius.NetData
