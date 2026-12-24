module

public import TheoremP.GradedMain

@[expose] public section
/-!
A disjunction law here is required only on the shared tail space and on its
local test. Its lower implication requires a multiplier that fits the current level. This file adapts the inference lemmas from GradedLogic, GradedMod,
GradedTerminal and the budget lemmas from GradedWitness to this interface.
The proof rules, including singleton identification, are unchanged.
-/
noncomputable section
namespace TheoremP.Graded.LocalGate
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d Δ D : ℕ} {E : System p σ V} {v : V} {G : Net p σ ι d}

/-- A gate certificate against the unflattened set of original gate children. -/
structure JoinLaw (E : System p σ V) (Δ : ℕ) (s : Finset ι) (B : ι → Poly p σ)
    (x : Poly p σ) (v : V) : Prop where
  upper : ∀ j ∈ s, ZeroAt E v (2*Δ) ((1-x)*B j)
  least : ∀ r (z : Poly p σ), z.totalDegree ≤ r → (∀ j ∈ s, ZeroAt E v r (z*B j)) →
    ZeroAt E v (r+Δ) (z*x)

structure Table (G : Net p σ ι d) (E : System p σ V) (Δ : ℕ) where
  B : ι → Poly p σ
  Shared : Submodule (ZMod p) V
  Test : ι → Submodule (ZMod p) V
  deg : ∀ i, (B i).totalDegree ≤ Δ
  bit : ∀ i, Boolean (B i)
  atom : ∀ {i x}, G.atGate i = .input x → B i = X x
  neg : ∀ {i j}, G.atGate i = .neg j → B i = 1-B j
  md : ∀ {i a s}, G.atGate i = .md a s → B i = modPoly a s B
  disj : ∀ {i s}, G.atGate i = .dis s → ∀ v ∈ Shared, v ∈ Test i → JoinLaw E Δ s B (B i) v

structure Witness (M : Table G E Δ) (D : ℕ) (v : V) : Prop where
  pos : 1 ≤ Δ
  room : 16*Δ ≤ D
  mem : v ∈ E.A 0
  live : v ∉ E.R D
  common : v ∈ M.Shared
  ok : ∀ i, v ∈ M.Test i
  reset : ∀ i, ZeroAt E v D (1-M.B i) → ZeroAt E v (2*Δ) (1-M.B i)

namespace Witness
variable {M : Table G E Δ} (h : Witness M D v)
  {s u : Finset ι} {i j k a b : ι}

def TrueAt (M : Table G E Δ) (v : V) (i : ι) :=
  ZeroAt E v (2*Δ) (1-M.B i)

lemma dn (M : Table G E Δ) (i) : (1-M.B i).totalDegree ≤ Δ := deg_neg (M.deg i)
include h

lemma upper (hi : G.dis i s) (j : ι) (hj : j ∈ s) :
    ZeroAt E v (2*Δ) ((1-M.B i)*M.B j) := by
  rcases hi with hi|rfl
  · exact (M.disj hi v h.common (h.ok i)).upper _ hj
  rw [mem_singleton.mp hj]
  apply ZeroAt.cube
  intro x hx
  rcases M.bit i x hx with e|e <;> simp [e]

set_option linter.unusedSectionVars false in
lemma least {z : Poly p σ} {r : ℕ} (hi : G.dis i s) (hz : z.totalDegree ≤ r)
    (hk : ∀ j ∈ s, ZeroAt E v r (z*M.B j)) :
    ZeroAt E v (r+Δ) (z*M.B i) := by
  rcases hi with hi|rfl
  · exact (M.disj hi v h.common (h.ok i)).least _ _ hz hk
  exact (hk _ (mem_singleton_self _)).up (by omega)

lemma entail {z : Poly p σ} (hi : G.dis i s) (h1 : TrueAt M v i)
    (hz : z.totalDegree ≤ 2*Δ)
    (hk : ∀ j ∈ s, ZeroAt E v (3*Δ) (z*M.B j)) :
    ZeroAt E v (4*Δ) z :=
  ((h.least hi (hz.trans (by omega)) hk).up (by omega)).split (ZeroAt.left h1 hz (by omega))

lemma finish {r : ℕ} (le : r ≤ 16*Δ) (hz : ZeroAt E v r (1-M.B i)) :
    TrueAt M v i := h.reset _ (hz.up (le.trans h.room))

lemma input {F : CNF σ} (inp : E.Input F) {C} (hc : C ∈ F) (hi : G.dis i s)
    (hl : ∀ l ∈ C, ∃ j ∈ s, G.matchLit j l) : TrueAt M v i := by
  apply h.finish (r:=4*Δ) (by omega)
  refine inp C hc Δ h.pos v h.mem _ (dn M i) ?_
  intro l he
  obtain ⟨j,hj,hm⟩ := hl l he
  have eq : M.B j = litVal p l := by
    unfold Net.matchLit at hm
    unfold litVal
    split at hm
    · next hr => rw [ite_eq_left hr,M.atom hm]
    · next hr => obtain ⟨a,hn,ha⟩ := hm; rw [ite_eq_right hr,M.neg hn,M.atom ha]
  rw [← eq]
  exact h.upper hi j hj

lemma weak (hj : G.dis j s) (he : i ∈ s) (hi : TrueAt M v i) :
    TrueAt M v j :=
  h.finish (r:=3*Δ) (by omega) (((h.upper hj _ he).up (by omega)).split
    (ZeroAt.left hi (dn M j) (by omega)))

lemma enlarge (hi : G.dis i s) (hj : G.dis j u) (le : s ⊆ u) (ht : TrueAt M v i) :
    TrueAt M v j :=
  h.finish (r:=4*Δ) (by omega) (h.entail hi ht ((dn M j).trans (by omega))
    fun _ hz => (h.upper hj _ (le hz)).up (by omega))

lemma merge (ha : G.dis a s) (hi : G.dis i (insert a u)) (hj : G.dis j (s ∪ u))
    (ht : TrueAt M v i) : TrueAt M v j := by
  apply h.finish (r:=4*Δ) (by omega)
  apply h.entail hi ht ((dn M j).trans (by omega))
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · exact (h.least ha (z:=1-M.B j) (r:=2*Δ) ((dn M j).trans (by omega)) (fun _ he => h.upper hj _ (mem_union_left _ he))).up (by omega)
  · exact (h.upper hj _ (mem_union_right _ hl)).up (by omega)

lemma nest (ha : G.dis a s) (hi : G.dis i (insert a u)) (hj : G.dis j (s ∪ u))
    (ht : TrueAt M v j) : TrueAt M v i := by
  apply h.finish (r:=4*Δ) (by omega)
  apply h.entail hj ht ((dn M i).trans (by omega))
  intro l hl
  rcases mem_union.mp hl with hl|hl
  · have hx := (h.upper hi a (mem_insert_self _ _)).right (M.deg l) (j:=3*Δ) (by omega)
    have hy := (h.upper ha l hl).left (dn M i) (j:=3*Δ) (by omega)
    convert hx.add hy using 1
    ring
  · exact (h.upper hi _ (mem_insert_of_mem hl)).up (by omega)

lemma cut (hn : G.atGate b = .neg a) (hi : G.dis i (insert a s))
    (hj : G.dis j (insert b u)) (hk : G.dis k (s ∪ u))
    (ti : TrueAt M v i) (tj : TrueAt M v j) : TrueAt M v k := by
  let z := 1-M.B k
  have side {a' i' : ι} {s' : Finset ι} (hr : G.dis i' (insert a' s')) (ht : TrueAt M v i')
      (hs : s' ⊆ s ∪ u) : ZeroAt E v (4*Δ) (z*(1-M.B a')) := by
    refine h.entail hr ht ((deg_mul (dn M k) (dn M a')).trans (by omega)) ?_
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · apply ZeroAt.cube
      intro x hx
      rcases M.bit l x hx with e|e <;> simp [e]
    · rw [mul_right_comm]
      exact (h.upper hk l (hs hl)).right (dn M a') (by omega)
  have hx := side hi ti (fun _ he => mem_union_left _ he)
  have hy := side hj tj (fun _ he => mem_union_right _ he)
  rw [M.neg hn,sub_sub_cancel] at hy
  exact h.finish (by omega) (hy.split hx)

lemma em (hn : G.atGate j = .neg i) (hk : G.dis k {i,j}) : TrueAt M v k := by
  have hx := h.upper hk _ (mem_insert_self _ _)
  have hy := h.upper hk j (by simp)
  rw [M.neg hn] at hy
  exact hx.split hy

lemma impossible (hi : G.dis i ∅) (ht : TrueAt M v i) : False := by
  have e := (h.entail hi ht (z:=1) (by simp) (by simp)).up (j:=D) (by have := h.room; omega)
  exact h.live (by simpa [ZeroAt] using e)

end Witness

namespace Witness
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d Δ D : ℕ} {E : System p σ V} {v : V} {G : Net p σ ι d}
  {M : Table G E Δ} (h : Witness M D v) {a b : ℕ} {i j k l : ι}
  {x y : Poly p σ}

structure Match (M : Table G E Δ) (v : V)
    (i : ι) (a : ℕ) (x : Poly p σ) : Prop where
  pos : 1 ≤ a
  deg : x.totalDegree ≤ a*Δ
  eqn : ZeroAt E v ((a+3)*Δ) (M.B i-x)

lemma leaf (M : Table G E Δ) (i) : Match M v i 1 (M.B i) :=
  ⟨le_rfl,by simpa using M.deg i, .cube (by simp)⟩

lemma notMatch (hx : Match M v i a x) (hn : G.atGate j = .neg i) :
    Match M v j a (1-x) := by
  refine ⟨hx.pos,deg_neg hx.deg,?_⟩
  rw [M.neg hn,show 1-M.B i-(1-x)=0-(M.B i-x) by ring]
  exact (ZeroAt.cube (by simp)).sub hx.eqn

include h
lemma two (hd : G.dis k {i,j}) :
    ZeroAt E v (4*Δ) (M.B k - either (M.B i) (M.B j)) := by
  let w := (1-M.B i)*(1-M.B j)
  have hw : ZeroAt E v (4*Δ) (w*M.B k) := by
    apply (h.least (z:=w) (r:=2*Δ) hd ((deg_mul (dn M i) (dn M j)).trans (by omega)) ?_).up (by omega)
    intro l hl
    apply ZeroAt.cube
    intro u hu
    rcases mem_insert.mp hl with rfl|hl
    · rcases M.bit l u hu with e|e <;> simp [w,e]
    · rw [mem_singleton.mp hl]
      rcases M.bit j u hu with e|e <;> simp [w,e]
  have hx := h.upper hd i (by simp)
  have hy := h.upper hd j (by simp)
  have hz := hx.right (M.deg j) (j:=4*Δ) (by omega)
  have he := hw.sub (((hx.up (j:=4*Δ) (by omega)).add (hy.up (by omega))).sub hz)
  convert he using 1
  unfold w either
  ring

lemma orMatch (hx : Match M v i a x) (hy : Match M v j b y)
    (hd : G.dis k {i,j}) : Match M v k (a+b) (either x y) := by
  have ea := Nat.mul_le_mul_right Δ hx.pos
  have eb := Nat.mul_le_mul_right Δ hy.pos
  refine ⟨by have := hx.pos; omega,?_,?_⟩
  · rw [Nat.add_mul]
    exact deg_neg (deg_mul (deg_neg hx.deg) (deg_neg hy.deg))
  have h1 := hx.eqn.right (dn M j) (j:=(a+b+3)*Δ) (by simp only [Nat.add_mul]; omega)
  have h2 := hy.eqn.left (deg_neg hx.deg) (j:=(a+b+3)*Δ) (by simp only [Nat.add_mul]; omega)
  have h3 := (h.two hd).up (j:=(a+b+3)*Δ) (by simp only [Nat.add_mul]; omega)
  convert (h3.add h1).add h2 using 1
  unfold either
  ring

lemma andMatch (hx : Match M v i a x) (hy : Match M v j b y)
    (hd : G.AndGate i j k) : Match M v k (a+b) (x*y) := by
  obtain ⟨_,_,_,hn,hq,ho,hk⟩ := hd
  have hr := notMatch (h.orMatch (notMatch hx hn) (notMatch hy hq) ho) hk
  simpa only [either,sub_sub_cancel] using hr

lemma equivMatch (hx : Match M v i a x) (hy : Match M v j b y)
    (hd : G.IffGate i j k) : Match M v k (a+b+(a+b)) (equivVal x y) := by
  obtain ⟨_,_,_,_,hn,hq,ho,hc,hk⟩ := hd
  exact h.andMatch (h.orMatch (notMatch hx hn) hy ho) (h.orMatch hx (notMatch hy hq) hc) hk

lemma holds (hx : Match M v i a x) (le : a+3 ≤ 16)
    (he : ∀ u : σ → ZMod p, (∀ k, u k*u k=u k) → eval u x=1) : TrueAt M v i := by
  have hz : ZeroAt E v ((a+3)*Δ) (1-x) := .cube (by
    intro u hu; rw [map_sub,map_one,he u hu,sub_self])
  apply h.finish (Nat.mul_le_mul_right Δ le)
  simpa only [sub_sub_sub_cancel_right] using hz.sub hx.eqn

lemma full {b x y z q : ι} (hs : G.Shift b x y z) (hf : G.Full b x y z q) : TrueAt M v q := by
  obtain ⟨_,_,_,_,hn,hx,hz,hr,he⟩ := hf
  have hil := h.andMatch (leaf M x) (notMatch (leaf M b) hn) hx
  have hir := h.andMatch (leaf M z) (leaf M b) hz
  apply h.holds (h.equivMatch (leaf M y) (h.orMatch hil hir hr) he) (by decide)
  intro u hu
  obtain ⟨a,s,eqx,eqy,eqz⟩ := hs
  rcases M.bit b u hu with hb|hb
  · have ey : eval u (M.B y) = eval u (M.B x) := by
      rw [M.md eqx,M.md eqy]
      simp [modPoly,Multiset.map_cons,Multiset.sum_cons,hb]
    rcases M.bit x u hu with e|e <;> simp [equivVal,either,hb,ey,e]
  · have ey : eval u (M.B y) = eval u (M.B z) := by
      rw [M.md eqy,M.md eqz]
      simp only [modPoly,Multiset.map_cons,Multiset.sum_cons,map_sub,map_one,map_pow,
        map_add,eval_C,hb]
      ring
    rcases M.bit z u hu with e|e <;> simp [equivVal,either,hb,ey,e]

lemma three (hd : G.dis l {i,j,k}) (taut : ∀ u : σ → ZMod p, (∀ a, u a*u a=u a) →
    eval u (M.B i)=1 ∨ eval u (M.B j)=1 ∨ eval u (M.B k)=1) : TrueAt M v l := by
  let f : Fin 3 → Poly p σ := ![M.B i,M.B j,M.B k]
  let z := 1-M.B l
  have ha : ZeroAt E v (4*Δ) (z * (1-∏ a, (1-f a))) := by
    refine ZeroAt.prod_join (i:=2*Δ) (a:=Δ) ?_ ?_ ?_
    · intro a _
      fin_cases a
      · exact h.upper hd i (by simp)
      · exact h.upper hd j (by simp)
      · exact h.upper hd k (by simp)
    · intro a _
      fin_cases a <;> exact M.deg _
    · rw [card_univ,Fintype.card_fin]; omega
  apply h.finish (r:=4*Δ) (by omega)
  refine ZeroAt.split (y:=∏ a, (1-f a)) (.cube ?_) ha
  intro u hu
  rcases taut u hu with e | e | e <;> simp [f,Fin.prod_univ_three,e]

omit h in
lemma switch (M : Table G E Δ) {w : ZMod p} (hb : G.Branch i j k w)
    {u : σ → ZMod p} (e : eval u (M.B i) = w) : eval u (M.B k) = eval u (M.B j) := by
  obtain ⟨a,s,hx,hy⟩ := hb
  rw [M.md hx,M.md hy]
  simp only [modPoly,Multiset.map_cons,Multiset.sum_cons,map_sub,map_one,map_pow,
    map_add,eval_C,e]
  ring

lemma branchRule (hb : G.Short i j k l) : TrueAt M v l := by
  cases hb with
  | a hs hn hr | b hs hn hr =>
    apply h.three hr
    intro u hu
    rw [M.neg hn,map_sub,map_one]
    rcases M.bit i u hu with e|e
    · rw [switch M hs e]
      rcases M.bit j u hu with f|f <;> simp [f]
    · exact Or.inl e
  | c hs hi hn hr | d hs hi hn hr =>
    apply h.three hr
    intro u hu
    rw [M.neg hi,M.neg hn,map_sub,map_one,map_sub,map_one]
    rcases M.bit i u hu with e|e
    · simp [e]
    · rw [switch M hs e]
      rcases M.bit j u hu with f|f <;> simp [f]

theorem sound {F : CNF σ} (inp : E.Input F) : ¬ Refutation G F := by
  rintro ⟨q,empty,proved⟩
  apply h.impossible empty
  clear empty
  induction proved with
  | input hc hi hl => exact h.input inp hc hi hl
  | weaken _ hi he ih => exact h.weak hi he ih
  | enlarge _ hi hj le ih => exact h.enlarge hi hj le ih
  | cut _ _ hn hi hj hk ti tj => exact h.cut hn hi hj hk ti tj
  | merge _ ha hi hj ti => exact h.merge ha hi hj ti
  | nest _ ha hi hj tj => exact h.nest ha hi hj tj
  | em hn hk => exact h.em hn hk
  | m1 hm =>
    apply h.holds (leaf M _) (by decide)
    intro x _
    rw [M.md hm,modPoly]
    simp [zero_pow (Nat.ne_of_gt (primePred p))]
  | m2 hn hm hi =>
    apply h.holds (leaf M _) (by decide)
    intro x _
    rw [M.neg hi,M.md hm,modPoly,map_sub,map_one,map_sub,map_one,map_pow,indicator]
    simp [hn]
  | m3 hs hf => exact h.full hs hf
  | short hs => exact h.branchRule hs

end Witness
open Submodule LinearMap
variable [FiniteDimensional (ZMod p) V] {η H κ : ℕ} {W Z : Submodule (ZMod p) V}
variable [Fintype ι]

theorem terminal (hc : Control E D η H κ) (win : GoodWindow E D η H W Z)
    (M : Table G E Δ) (hΔ : 1 ≤ Δ) (hD : 16*Δ ≤ D)
    (hv : gap W M.Shared + (∑ i, gap W (M.Test i)) + Fintype.card ι * κ < finrank (ZMod p) W) :
    ∃ v, Witness M D v := by
  classical
  have hreset (i : ι) := reset_one hc win.sub (show 2*Δ ≤ D by omega) (1-M.B i)
    ((deg_neg (M.deg i)).trans (by omega))
  choose C hC hCr using hreset
  let T := fun i => M.Test i ⊓ C i
  have hbound : gap W (M.Shared ⊓ ⨅ i ∈ univ, T i) < finrank (ZMod p) W := by
    refine (gap_inf_le _ _ _).trans_lt ?_
    refine (Nat.add_le_add_left (gap_sum_le W univ T) _).trans_lt ?_
    have hstep (i : ι) : gap W (T i) ≤ gap W (M.Test i) + κ :=
      (gap_inf_le _ _ _).trans (Nat.add_le_add_left (hC i) _)
    have hh := sum_le_sum (s:=univ) (fun i _ => hstep i)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
    rw [add_assoc] at hv
    exact (Nat.add_le_add_left hh _).trans_lt hv
  have hne : W ⊓ (M.Shared ⊓ ⨅ i ∈ univ, T i) ≠ ⊥ := by
    intro hz
    rw [gap,hz,finrank_bot,Nat.sub_zero] at hbound
    exact (lt_irrefl _ hbound)
  obtain ⟨v,⟨hw,hs,hv⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hall (i : ι) : v ∈ T i :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv i) (mem_univ i)
  exact ⟨v,hΔ,hD,win.sub hw,fun hr => hn (Submodule.disjoint_def.mp win.disj v hw hr),
    hs, fun i => (hall i).1,fun i => hCr i _ (hall i).2⟩


lemma contraction_budget (r m : ℕ) (hsmall : m ≤ 2^r) :
    4 * 3^(6*(r+1)) * m < 4^(6*(r+1)) := by
  have h := ModFrege.compare r
  have hpow : 4 * 3^(6*(r+1)) * (2^r)^2 < 4^(6*(r+1)) := by
    rw [show 6*(r+1)=3*(r+1)*2 by omega, pow_mul (3:ℕ), pow_mul (4:ℕ)]
    have hsq := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow] at hsq
    exact hsq
  have hl : m ≤ (2^r)^2 :=
    hsmall.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact (Nat.mul_le_mul_left _ hl).trans_lt hpow

end TheoremP.Graded.LocalGate
