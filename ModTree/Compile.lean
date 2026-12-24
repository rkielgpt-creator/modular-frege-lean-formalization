module
public import ModTree.Syntax

@[expose] public section
noncomputable section
open Classical Finset ModFrege
namespace ModTree
variable {p : ℕ} {σ : Type}
open ModTree.Tree

@[simp] theorem size_nil : size ([] : Script p σ) = 0 := rfl
@[simp] theorem size_cons (a : Tree p σ) (l : Script p σ) :
    size (a :: l) = a.size + size l := rfl
@[simp] theorem depth_nil : depth ([] : Script p σ) = 0 := rfl
@[simp] theorem depth_cons (a : Tree p σ) (l : Script p σ) :
    depth (a :: l) = max a.depth (depth l) := rfl

theorem size_of_mem {l : Script p σ} {a : Tree p σ} (h : a ∈ l) :
    a.size ≤ size l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [size_cons]; omega
    · have h' := ih h
      simp only [size_cons]; omega

theorem depth_of_mem {l : Script p σ} {a : Tree p σ} (h : a ∈ l) :
    a.depth ≤ depth l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem depth_le {d : ℕ} {l : Script p σ} :
    depth l ≤ d ↔ ∀ a ∈ l, a.depth ≤ d := by
  constructor
  · exact fun h a ha => (depth_of_mem ha).trans h
  · induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      exact max_le (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

@[simp] theorem names_mem {l : Script p σ} {a : Tree p σ} :
    a ∈ names l ↔ ∃ t ∈ l, t.name = a := by simp [names]
@[simp] theorem names_cons (a : Tree p σ) (l : Script p σ) :
    names (a::l) = insert a.name (names l) := by
  ext x; simp [names]
@[simp] theorem names_nil : names ([] : Script p σ) = ∅ := by simp [names]
theorem names_append (l : Script p σ) (a : Tree p σ) :
    names (l ++ [a]) = insert a.name (names l) := by
  ext x; simp [names]
theorem names_bag {l : Script p σ} {a : Tree p σ} :
    a ∈ names l ↔ a ∈ bag l := by simp [names,bag]

def Tree.gate : Tree p σ → Gate p σ (Tree p σ)
  | .var x => .input x
  | .extra n => .extra n
  | .neg a => .neg a
  | .dis l => .dis l.toFinset
  | .md r l => .md r l

theorem Tree.pack_rule (s : Finset (Tree p σ)) :
    (Tree.pack s).gate = .dis s ∨ s = {Tree.pack s} := by
  unfold Tree.pack
  split
  · rename_i h
    right
    exact (Finset.card_eq_one.mp h).choose_spec
  · left
    simp [Tree.gate]

theorem smaller {a u : Tree p σ} (h : Gate.child u a.gate) :
    u.size < a.size := by
  cases a with
  | var x => simp [Tree.gate, Gate.child] at h
  | extra n => simp [Tree.gate, Gate.child] at h
  | neg t =>
    have h' : u = t := h
    subst u
    simp [Tree.size]
  | dis l =>
    have hm : u ∈ l := by simpa [Tree.gate, Gate.child] using h
    have hs := size_of_mem hm
    simp only [Tree.size]
    unfold ModTree.size at hs
    omega
  | md r l =>
    have hm : u ∈ l := by simpa [Tree.gate, Gate.child] using h
    have hs := size_of_mem hm
    simp only [Tree.size]
    unfold ModTree.size at hs
    omega

structure Closed (S : Finset (Tree p σ)) (d : ℕ) : Prop where
  depth : ∀ a ∈ S, a.depth ≤ d
  sub : ∀ a ∈ S, ∀ u, Gate.child u a.gate → u ∈ S

namespace Closed
variable {S T : Finset (Tree p σ)} {d e : ℕ}
theorem inc (h : Closed S d) (q : d ≤ e) : Closed S e :=
  ⟨fun a ha => (h.depth a ha).trans q, h.sub⟩
theorem union (h : Closed S d) (k : Closed T d) : Closed (S ∪ T) d := by
  constructor
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact h.depth a ha
    · exact k.depth a ha
  · intro a ha u hu
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (h.sub a ha u hu)
    · exact Finset.mem_union_right _ (k.sub a ha u hu)

theorem adjoin {a : Tree p σ} (h : Closed S d) (q : a.depth ≤ d)
    (child : ∀ u, Gate.child u a.gate → u ∈ S) : Closed (insert a S) d := by
  constructor
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact q
    · exact h.depth b hb
  · intro b hb u hu
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact child u hu
    · exact h.sub b hb u hu

theorem pack (h : Closed S d) (q : T ⊆ S) :
    Closed (insert (Tree.pack T) S) (d+1) := by
  by_cases one : T.card = 1
  · have hh : T = {Tree.pack T} := by
      unfold Tree.pack
      rw [dif_pos one]
      exact (Finset.card_eq_one.mp one).choose_spec
    have hp : Tree.pack T ∈ S := q ((congrArg (fun s => Tree.pack T ∈ s) hh).mpr (Finset.mem_singleton_self _))
    rw [Finset.insert_eq_of_mem hp]
    exact h.inc (Nat.le_succ d)
  · have hp : Tree.pack T = .dis T.toList := dif_neg one
    rw [hp]
    apply (h.inc (Nat.le_succ d)).adjoin
    · simp only [Tree.depth]
      have hh : ModTree.depth T.toList ≤ d :=
        depth_le.mpr (fun a ha => h.depth a (q (by simpa using ha)))
      unfold ModTree.depth at hh
      omega
    · intro u hu
      apply q
      simpa [Tree.gate,Gate.child] using hu

theorem md {l : Script p σ} (h : Closed S d) (q : names l ⊆ S) (r : ZMod p) :
    Closed (insert (Tree.modName r (bag l)) S) (d+1) := by
  apply (h.inc (Nat.le_succ d)).adjoin
  · unfold Tree.modName
    simp only [Tree.depth]
    have hh : ModTree.depth (bag l).toList ≤ d :=
      depth_le.mpr (fun a ha => h.depth a (q (names_bag.mpr (by simpa using ha))))
    unfold ModTree.depth at hh
    omega
  · intro u hu
    apply q
    apply names_bag.mpr
    simpa [Tree.modName,Tree.gate,Gate.child] using hu

end Closed

def Tree.ok (a : Tree p σ) :=
  Closed a.pool a.depth ∧ a.name ∈ a.pool ∧ a.pool.card ≤ a.size

def Good (l : Script p σ) :=
  Closed (forest l) (depth l) ∧ names l ⊆ forest l ∧ (forest l).card ≤ size l

theorem empty_closed (d : ℕ) : Closed (∅ : Finset (Tree p σ)) d :=
  ⟨by simp, by simp⟩

mutual
  theorem tree_ok (a : Tree p σ) : a.ok := by
    cases a with
    | var x =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Tree.pool, Tree.depth]
        apply (empty_closed 0).adjoin
        · simp [Tree.depth]
        · simp [Tree.gate, Gate.child]
      · simp [Tree.name, Tree.pool]
      · simp [Tree.pool, Tree.size]
    | extra n =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Tree.pool, Tree.depth]
        apply (empty_closed 0).adjoin
        · simp [Tree.depth]
        · simp [Tree.gate, Gate.child]
      · simp [Tree.name, Tree.pool]
      · simp [Tree.pool, Tree.size]
    | neg a =>
      obtain ⟨h,ha,hcard⟩ := tree_ok a
      refine ⟨?_, ?_, ?_⟩
      · simp only [Tree.pool,Tree.depth]
        apply h.adjoin
        · simpa [Tree.depth] using h.depth a.name ha
        · intro u hu
          have eq : u = a.name := hu
          simpa [eq] using ha
      · simp [Tree.pool, Tree.name]
      · simp only [Tree.pool, Tree.size]
        exact (Finset.card_insert_le _ _).trans (by omega)
    | dis l =>
      obtain ⟨h,hs,hcard⟩ := compiled l
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Tree.pool,Tree.depth,depth] using h.pack hs
      · simp [Tree.pool,Tree.name,names]
      · simp only [Tree.pool,Tree.size]
        exact (Finset.card_insert_le _ _).trans (by simpa [size] using Nat.add_le_add_right hcard 1)
    | md r l =>
      obtain ⟨h,hs,hcard⟩ := compiled l
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Tree.pool,Tree.depth,depth] using h.md hs r
      · simp [Tree.pool,Tree.name,bag]
      · simp only [Tree.pool,Tree.size]
        exact (Finset.card_insert_le _ _).trans (by simpa [size] using Nat.add_le_add_right hcard 1)
  theorem compiled (l : Script p σ) : Good l := by
    cases l with
    | nil => exact ⟨empty_closed _, by simp [forest], by simp [forest]⟩
    | cons a l =>
      obtain ⟨ha,ham,haC⟩ := tree_ok a
      obtain ⟨hl,hlm,hlC⟩ := compiled l
      refine ⟨?_, ?_, ?_⟩
      · simp only [forest,depth_cons]
        exact (ha.inc (le_max_left _ _)).union (hl.inc (le_max_right _ _))
      · simp only [names_cons,forest]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_union_left _ ham
        · exact Finset.mem_union_right _ (hlm hx)
      · simp only [forest,size_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add haC hlC)
end

noncomputable instance (priority := 2000) nodeEq (S : Finset (Tree p σ)) : DecidableEq ↥S :=
  fun a b => Classical.propDecidable (a = b)

namespace Closed
variable {S : Finset (Tree p σ)} {d : ℕ}

noncomputable def intern (z : ↥S) (a : Tree p σ) : ↥S :=
  if h : a ∈ S then ⟨a,h⟩ else z

theorem actual (z : ↥S) {a : Tree p σ} (h : a ∈ S) :
    (intern z a).val = a := by simp [intern,h]

def node (z : ↥S) (a : Tree p σ) : ↥S := intern z a.name
def group (z : ↥S) (l : Script p σ) : Finset ↥S := (l.map (node z)).toFinset
def args (z : ↥S) (l : Script p σ) : Multiset ↥S := l.map (node z)

@[simp] theorem group_nil (z : ↥S) : group z [] = ∅ := by simp [group]
@[simp] theorem group_cons (z : ↥S) (a : Tree p σ) (l : Script p σ) :
    group z (a::l) = insert (node z a) (group z l) := by simp [group]
theorem group_append (z : ↥S) (l k : Script p σ) :
    group z (l++k) = group z l ∪ group z k := by simp [group,List.toFinset_append]
@[simp] theorem args_nil (z : ↥S) : args z [] = 0 := rfl
@[simp] theorem args_cons (z : ↥S) (a : Tree p σ) (l : Script p σ) :
    args z (a::l) = node z a ::ₘ args z l := rfl

theorem table_group (z : ↥S) (l : Script p σ) :
    (names l).image (intern z) = group z l := by
  ext i; simp [names, group, node, Finset.mem_image]

theorem table_args (z : ↥S) (l : Script p σ) :
    (bag l).map (intern z) = args z l := by
  simp [bag,args,List.map_map,Function.comp_def] <;> rfl

def gate (z i : ↥S) : Gate p σ ↥S :=
  match i.val.gate with
  | .input x => .input x
  | .extra n => .extra n
  | .neg a => .neg (intern z a)
  | .dis s => .dis (s.image (intern z))
  | .md r s => .md r (s.map (intern z))

theorem child (c : Closed S d) (z : ↥S) {i j : ↥S}
    (h : Gate.child j (gate z i)) : Gate.child j.val i.val.gate := by
  generalize hg : i.val.gate = g
  unfold gate at h
  rw [hg] at h
  cases g with
  | input x => cases h
  | extra n => cases h
  | neg a =>
    have hj : j = intern z a := h
    have ha := c.sub _ i.property a (by rw [hg]; rfl)
    rw [hj, actual z ha]
    rfl
  | dis s =>
    have hj : j ∈ s.image (intern z) := h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have has := c.sub _ i.property a (by simpa [hg,Gate.child] using ha)
    simpa [Gate.child,actual z has] using ha
  | md r s =>
    have hj : j ∈ s.map (intern z) := h
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hj
    have has := c.sub _ i.property a (by simpa [hg,Gate.child] using ha)
    simpa [Gate.child,actual z has] using ha

def net (c : Closed S d) (z : ↥S) : Net p σ ↥S d where
  atGate := gate z
  rank i := i.val.size
  depth i := i.val.depth
  before := fun h => smaller (c.child z h)
  limit i := c.depth _ i.property
  lowerNeg := by
    intro i j h
    have hh := c.child z (i:=i) (j:=j) (by rw [h]; rfl)
    cases hi : i.val <;> simp [gate,hi,Tree.gate] at h
    case neg a =>
      have ha : j.val = a := by simpa [hi,Tree.gate,Gate.child] using hh
      simp [hi,ha,Tree.depth]
  lowerOr := by
    intro i s h j hj
    have hh := c.child z (i:=i) (j:=j) (by rw [h]; exact hj)
    cases hi : i.val <;> simp [gate,hi,Tree.gate] at h
    case dis l =>
      have hm : j.val ∈ l := by simpa [hi,Tree.gate,Gate.child] using hh
      have hd := depth_of_mem hm
      simp only [hi,Tree.depth]
      exact Nat.lt_succ_of_le hd
  lowerMod := by
    intro i r s h j hj
    have hh := c.child z (i:=i) (j:=j) (by rw [h]; exact hj)
    cases hi : i.val <;> simp [gate,hi,Tree.gate] at h
    case md r l =>
      have hm : j.val ∈ l := by simpa [hi,Tree.gate,Gate.child] using hh
      have hd := depth_of_mem hm
      simp only [hi,Tree.depth]
      exact Nat.lt_succ_of_le hd

theorem pool_neg (c : Closed S d) {a : Tree p σ} (h : a.neg.name ∈ S) :
    a.name ∈ S := by
  exact c.sub _ h _ (by simp [Tree.name,Tree.gate,Gate.child])

theorem pool_dis (c : Closed S d) {l : Script p σ} (h : (Tree.dis l).name ∈ S) :
    names l ⊆ S := by
  intro a ha
  have hp : (Tree.dis l).name = Tree.pack (names l) := by simp [Tree.name,names]
  rw [hp] at h
  rcases Tree.pack_rule (names l) with hr | hr
  · exact c.sub _ h _ (by simpa [hr,Gate.child] using ha)
  · rw [hr] at ha
    have he := Finset.mem_singleton.mp ha
    simpa [he] using h

theorem pool_child (c : Closed S d) {a : Tree p σ} {l : Script p σ}
    (h : (Tree.dis l).name ∈ S) (ha : a ∈ l) : a.name ∈ S :=
  c.pool_dis h (names_mem.mpr ⟨a,ha,rfl⟩)

theorem variable_gate (c : Closed S d) (z : ↥S) {x : σ}
    (h : (Tree.var x : Tree p σ).name ∈ S) :
    (c.net z).atGate (node z (Tree.var x)) = .input x := by
  change gate z (node z (Tree.var x)) = .input x
  unfold gate
  rw [show (node z (Tree.var x)).val = (Tree.var x : Tree p σ).name from actual z h]
  simp [Tree.name,Tree.gate]

theorem neg (c : Closed S d) (z : ↥S) {a : Tree p σ}
    (h : a.neg.name ∈ S) :
    (c.net z).atGate (node z a.neg) = .neg (node z a) := by
  change gate z (node z a.neg) = .neg (node z a)
  unfold gate
  rw [show (node z a.neg).val = a.neg.name from actual z h]
  simp [Tree.name,Tree.gate,node]

theorem dis (c : Closed S d) (z : ↥S) {l : Script p σ}
    (h : (Tree.dis l).name ∈ S) :
    (c.net z).dis (node z (Tree.dis l)) (group z l) := by
  unfold Net.dis
  rcases Tree.pack_rule (names l) with hr | hr
  · left
    change gate z (node z (Tree.dis l)) = .dis (group z l)
    unfold gate
    rw [show (node z (Tree.dis l)).val = (Tree.dis l).name from actual z h]
    rw [show (Tree.dis l).name = Tree.pack (names l) from by simp [Tree.name,names]]
    change (match (Tree.pack (names l)).gate with
      | .input x => Gate.input x
      | .extra n => Gate.extra n
      | .neg a => Gate.neg (intern z a)
      | .dis s => Gate.dis (s.image (intern z))
      | .md r s => Gate.md r (s.map (intern z))) = _
    rw [hr]
    exact congrArg Gate.dis (table_group z l)
  · right
    rw [← table_group z l, hr, Finset.image_singleton]
    simp [node,Tree.name,names]

theorem mod_gate (c : Closed S d) (z : ↥S) {l : Script p σ} {r : ZMod p}
    (h : (Tree.md r l).name ∈ S) :
    (c.net z).atGate (node z (Tree.md r l)) = .md r (args z l) := by
  change gate z (node z (Tree.md r l)) = _
  unfold gate
  rw [show (node z (Tree.md r l)).val = (Tree.md r l).name from actual z h]
  simp [Tree.name,Tree.modName,Tree.gate,args,node,Function.comp_def] <;> rfl

theorem branch (c : Closed S d) (z : ↥S) {b : Tree p σ} {l : Script p σ}
    {r k : ZMod p} (hM : (Tree.md (r-k) l).name ∈ S)
    (hY : (Tree.md r (b::l)).name ∈ S) :
    (c.net z).Branch (node z b) (node z (Tree.md (r-k) l))
      (node z (Tree.md r (b::l))) k := by
  exact ⟨r,args z l,c.mod_gate z hM,by simpa using c.mod_gate z hY⟩

theorem positive (c : Closed S d) (z : ↥S) {b : Tree p σ} {l : Script p σ}
    {r : ZMod p} (hM : (Tree.md r l).name ∈ S) (hY : (Tree.md r (b::l)).name ∈ S) :
    (c.net z).Branch (node z b) (node z (Tree.md r l)) (node z (Tree.md r (b::l))) 0 := by
  simpa using c.branch z (k:=0) (by simpa using hM) hY

theorem literal (c : Closed S d) (z : ↥S) {y : Lit σ}
    (h : (Tree.lit y : Tree p σ).name ∈ S) :
    (c.net z).matchLit (node z (Tree.lit y)) y := by
  rcases y with ⟨x,b⟩
  cases b with
  | false =>
    simp only [Tree.lit, Bool.false_eq_true, if_false] at h ⊢
    change (c.net z).matchLit (node z (Tree.neg (Tree.var x))) (x,false)
    simp only [Net.matchLit, Bool.false_eq_true, if_false]
    exact ⟨node z (Tree.var x), c.neg z h, c.variable_gate z (c.pool_neg h)⟩
  | true =>
    simp only [Tree.lit, if_true] at h ⊢
    exact c.variable_gate z h

theorem binary (c : Closed S d) (z : ↥S) {a b : Tree p σ}
    (h : (a.either b).name ∈ S) :
    (c.net z).dis (node z (a.either b)) {node z a,node z b} ∧
      a.name ∈ S ∧ b.name ∈ S := by
  have hl : (Tree.dis [a,b]).name ∈ S := h
  exact ⟨by simpa [Tree.either] using c.dis z hl,
    c.pool_child hl (by simp), c.pool_child hl (by simp)⟩

theorem ternary (c : Closed S d) (z : ↥S) {a b e : Tree p σ}
    (h : (Tree.dis [a,b,e]).name ∈ S) :
    (c.net z).dis (node z (Tree.dis [a,b,e])) {node z a,node z b,node z e} ∧
      a.name ∈ S ∧ b.name ∈ S ∧ e.name ∈ S := by
  exact ⟨by simpa using c.dis z h, c.pool_child h (by simp),
    c.pool_child h (by simp),c.pool_child h (by simp)⟩

theorem conj (c : Closed S d) (z : ↥S) {a b : Tree p σ}
    (h : (a.both b).name ∈ S) :
    (c.net z).AndGate (node z a) (node z b) (node z (a.both b)) ∧
      a.name ∈ S ∧ b.name ∈ S := by
  have h' : (a.neg.either b.neg).neg.name ∈ S := h
  have he := c.pool_neg h'
  obtain ⟨hd,ha,hb⟩ := c.binary z he
  exact ⟨⟨node z a.neg,node z b.neg,node z (a.neg.either b.neg),
    c.neg z ha,c.neg z hb,hd,c.neg z h'⟩,c.pool_neg ha,c.pool_neg hb⟩

theorem iffGate (c : Closed S d) (z : ↥S) {a b : Tree p σ}
    (h : (a.equivalence b).name ∈ S) :
    (c.net z).IffGate (node z a) (node z b) (node z (a.equivalence b)) ∧
      a.name ∈ S ∧ b.name ∈ S := by
  have h' : ((a.neg.either b).both (a.either b.neg)).name ∈ S := h
  obtain ⟨hc,hu,hv⟩ := c.conj z h'
  obtain ⟨du,na,bb⟩ := c.binary z hu
  obtain ⟨dv,aa,nb⟩ := c.binary z hv
  exact ⟨⟨node z a.neg,node z b.neg,node z (a.neg.either b),node z (a.either b.neg),
    c.neg z na,c.neg z nb,du,dv,hc⟩,aa,bb⟩

theorem logical (c : Closed S d) (z : ↥S) {b : Tree p σ} {l : Script p σ}
    {F : CNF σ} {r : ZMod p} (h : (Tree.recurrence r l b).name ∈ S) :
    Proved (c.net z) F (node z (Tree.recurrence r l b)) := by
  let X := Tree.md r l
  let Y := Tree.md r (b::l)
  let Z := Tree.md (r-1) l
  have h' : (Y.equivalence ((X.both b.neg).either (Z.both b))).name ∈ S := h
  obtain ⟨he,hY,hR⟩ := c.iffGate z h'
  obtain ⟨hr,hl,hs⟩ := c.binary z hR
  obtain ⟨cl,hX,hn⟩ := c.conj z hl
  obtain ⟨cr,hZ,hb⟩ := c.conj z hs
  have shift : (c.net z).Shift (node z b) (node z X) (node z Y) (node z Z) := by
    exact ⟨r,args z l,c.mod_gate z hX,by simpa [Y] using c.mod_gate z hY,
      c.mod_gate z hZ⟩
  exact Proved.m3 shift ⟨node z b.neg,node z (X.both b.neg),node z (Z.both b),
    node z ((X.both b.neg).either (Z.both b)),c.neg z hn,cl,cr,hr,he⟩
end Closed

namespace Closed
variable {S : Finset (Tree p σ)} {d : ℕ}

theorem translate {a : Tree p σ} {l : Script p σ}
    (c : Closed S d) (z : ↥S) {F : CNF σ}
    (h : Step F l a) (hs : names l ⊆ S)
    (prev : ∀ x, Seen l x → Proved (c.net z) F (node z x))
    (ha : a.name ∈ S) : Proved (c.net z) F (node z a) := by
  have memSeen : ∀ x, Seen l x → x.name ∈ S := fun x hx => hs hx
  cases h with
  | @hyp C hC =>
    have hD : (Tree.dis (C.toList.map Tree.lit)).name ∈ S := ha
    apply Proved.input hC (c.dis z hD)
    intro q hq
    have hm : (Tree.lit q : Tree p σ) ∈ C.toList.map Tree.lit :=
      List.mem_map.mpr ⟨q, by simpa using hq,rfl⟩
    refine ⟨node z (Tree.lit q), ?_, c.literal z (c.pool_child hD hm)⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨Tree.lit q,hm,rfl⟩)
  | @weaken a b hprev =>
    obtain ⟨hd,_,_⟩ := c.binary z ha
    exact Proved.weaken (prev a hprev) hd (by simp)
  | @enlarge s t hprev =>
    have hi := c.dis z (memSeen _ hprev)
    have hj := c.dis z ha
    exact Proved.enlarge (prev _ hprev) hi hj (by rw [group_append]; exact Finset.subset_union_left)
  | @cut a s t hi hj =>
    have h1 := memSeen _ hi
    have h2 := memSeen _ hj
    have hn := c.pool_child (a:=a.neg) h2 (by simp)
    apply Proved.cut (prev _ hi) (prev _ hj) (c.neg z hn)
    · simpa only [group_cons] using c.dis z h1
    · simpa only [group_cons] using c.dis z h2
    · simpa only [group_append] using c.dis z ha
  | @merge s t hi =>
    have h1 := memSeen _ hi
    have hs' := c.pool_child (a:=Tree.dis s) h1 (by simp)
    apply Proved.merge (prev _ hi) (c.dis z hs')
    · simpa only [group_cons] using c.dis z h1
    · simpa only [group_append] using c.dis z ha
  | @nest s t hj =>
    have hs' := c.pool_child (a:=Tree.dis s) ha (by simp)
    apply Proved.nest (prev _ hj) (c.dis z hs')
    · simpa only [group_cons] using c.dis z ha
    · simpa only [group_append] using c.dis z (memSeen _ hj)
  | em a =>
    obtain ⟨hd,_,hn⟩ := c.binary z ha
    exact Proved.em (c.neg z hn) hd
  | m1 =>
    exact Proved.m1 (by simpa using c.mod_gate z ha)
  | m2 hr =>
    exact Proved.m2 hr (by simpa using c.mod_gate z (c.pool_neg ha)) (c.neg z ha)
  | m3 r s b =>
    exact c.logical z ha
  | low1 r s b =>
    obtain ⟨hd,hb,hM,hn⟩ := c.ternary z ha
    have hY := c.pool_neg hn
    exact Proved.short (Net.Short.a (c.positive z hM hY) (c.neg z hn) hd)
  | low2 r s b =>
    obtain ⟨hd,hb,hn,hY⟩ := c.ternary z ha
    have hM := c.pool_neg hn
    exact Proved.short (Net.Short.b (c.positive z hM hY) (c.neg z hn) hd)
  | low3 r s b =>
    obtain ⟨hd,hnB,hnY,hM⟩ := c.ternary z ha
    have hY := c.pool_neg hnY
    exact Proved.short (Net.Short.c (c.branch z hM hY) (c.neg z hnB) (c.neg z hnY) hd)
  | low4 r s b =>
    obtain ⟨hd,hnB,hY,hnM⟩ := c.ternary z ha
    have hM := c.pool_neg hnM
    exact Proved.short (Net.Short.d (c.branch z hM hY) (c.neg z hnB) (c.neg z hnM) hd)

theorem lines (c : Closed S d) (z : ↥S) {l : Script p σ} {F : CNF σ}
    (h : Valid F l) (hs : names l ⊆ S) :
    ∀ x, Seen l x → Proved (c.net z) F (node z x) := by
  induction h with
  | nil => intro x hx; simp [Seen] at hx
  | @append l a b hvalid hstep hab ih =>
    have hprev : names l ⊆ S := fun x hx => hs (by rw [names_append]; exact Finset.mem_insert_of_mem hx)
    have hnew : a.name ∈ S := by
      rw [hab]
      apply hs
      rw [names_append]
      exact Finset.mem_insert_self _ _
    have hdone := c.translate z hstep hprev (ih hprev) hnew
    intro x hx
    have hx' : x.name ∈ insert b.name (names l) := by simpa [Seen,names_append] using hx
    rcases Finset.mem_insert.mp hx' with hx | hx
    · have e : node z x = node z a := by unfold node; rw [hx,hab]
      rw [e]
      exact hdone
    · exact ih hprev x hx
end Closed

theorem Refutes.last {F : CNF σ} {l : Script p σ} (h : Refutes F l) :
    Seen l (Tree.dis []) := by
  obtain ⟨pre,rfl⟩ := h.2
  simp [Seen,names_append]

theorem Refutes.compile {F : CNF σ} {l : Script p σ} {d : ℕ}
    (h : Refutes F l) (hd : depth l ≤ d) :
    ∃ G : Net p σ ↥(forest l) d, Refutation G F ∧ Fintype.card ↥(forest l) ≤ size l := by
  obtain ⟨hc,hs,hcard⟩ := compiled l
  have c := hc.inc hd
  have hlast : (Tree.dis ([] : Script p σ)).name ∈ forest l := hs h.last
  let z : ↥(forest l) := ⟨_,hlast⟩
  refine ⟨c.net z, ⟨?_, ?_⟩⟩
  · refine ⟨Closed.node z (.dis []), ?_, c.lines z h.1 hs _ h.last⟩
    simpa using c.dis z hlast
  · simpa using hcard
end ModTree

#print axioms ModTree.Refutes.compile
#print axioms ModTree.compiled

