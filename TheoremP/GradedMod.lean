module

public import TheoremP.GradedLogic

@[expose] public section
/-! Charge (a+3)Δ for a template with a leaf occurrences. -/
noncomputable section
namespace TheoremP.Graded.Witness
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d t Δ D : ℕ} {E : System p σ V} {v : V} {G : Net p σ ι d}
  {M : Assignment G t Δ} (h : Witness M E D v) {a b : ℕ} {i j k l : ι}
  {x y : Poly p σ}

structure Match (M : Assignment G t Δ) (E : System p σ V) (v : V)
    (i : ι) (a : ℕ) (x : Poly p σ) : Prop where
  pos : 1 ≤ a
  deg : x.totalDegree ≤ a*Δ
  eqn : ZeroAt E v ((a+3)*Δ) (M.B i-x)

lemma leaf (M : Assignment G t Δ) (i) : Match M E v i 1 (M.B i) :=
  ⟨le_rfl,by simpa using M.deg i, .cube (by simp)⟩

lemma notMatch (hx : Match M E v i a x) (hn : G.atGate j = .neg i) :
    Match M E v j a (1-x) := by
  refine ⟨hx.pos,deg_neg hx.deg,?_⟩
  rw [M.neg hn,show 1-M.B i-(1-x)=0-(M.B i-x) by ring]
  exact (ZeroAt.cube (by simp)).sub hx.eqn

include h
lemma two (hd : G.dis k {i,j}) :
    ZeroAt E v (4*Δ) (M.B k - either (M.B i) (M.B j)) := by
  let w := (1-M.B i)*(1-M.B j)
  have hw : ZeroAt E v (4*Δ) (w*M.B k) := by
    apply (h.least (z:=w) (r:=0) hd ?_).up (by omega)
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

lemma orMatch (hx : Match M E v i a x) (hy : Match M E v j b y)
    (hd : G.dis k {i,j}) : Match M E v k (a+b) (either x y) := by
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

lemma andMatch (hx : Match M E v i a x) (hy : Match M E v j b y)
    (hd : G.AndGate i j k) : Match M E v k (a+b) (x*y) := by
  obtain ⟨_,_,_,hn,hq,ho,hk⟩ := hd
  have hr := notMatch (h.orMatch (notMatch hx hn) (notMatch hy hq) ho) hk
  simpa only [either,sub_sub_cancel] using hr

lemma equivMatch (hx : Match M E v i a x) (hy : Match M E v j b y)
    (hd : G.IffGate i j k) : Match M E v k (a+b+(a+b)) (equivVal x y) := by
  obtain ⟨_,_,_,_,hn,hq,ho,hc,hk⟩ := hd
  exact h.andMatch (h.orMatch (notMatch hx hn) hy ho) (h.orMatch hx (notMatch hy hq) hc) hk

lemma holds (hx : Match M E v i a x) (le : a+3 ≤ 16)
    (he : ∀ u : σ → ZMod p, (∀ k, u k*u k=u k) → eval u x=1) : TrueAt M E v i := by
  have hz : ZeroAt E v ((a+3)*Δ) (1-x) := .cube (by
    intro u hu; rw [map_sub,map_one,he u hu,sub_self])
  apply h.finish (Nat.mul_le_mul_right Δ le)
  simpa only [sub_sub_sub_cancel_right] using hz.sub hx.eqn

lemma full {b x y z q : ι} (hs : G.Shift b x y z) (hf : G.Full b x y z q) : TrueAt M E v q := by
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
    eval u (M.B i)=1 ∨ eval u (M.B j)=1 ∨ eval u (M.B k)=1) : TrueAt M E v l := by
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
lemma switch (M : Assignment G t Δ) {w : ZMod p} (hb : G.Branch i j k w)
    {u : σ → ZMod p} (e : eval u (M.B i) = w) : eval u (M.B k) = eval u (M.B j) := by
  obtain ⟨a,s,hx,hy⟩ := hb
  rw [M.md hx,M.md hy]
  simp only [modPoly,Multiset.map_cons,Multiset.sum_cons,map_sub,map_one,map_pow,
    map_add,eval_C,e]
  ring

lemma branchRule (hb : G.Short i j k l) : TrueAt M E v l := by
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

end TheoremP.Graded.Witness
