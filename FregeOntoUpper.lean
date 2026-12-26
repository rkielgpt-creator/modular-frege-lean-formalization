module

public import ModTree.Compile
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset
noncomputable section
namespace FregeOntoUpper
open ModFrege ModTree
open ModTree.Tree
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {p : ℕ} {σ : Type}

def lineOK (cap : ℕ) (a : Tree p σ) : Prop := a.size ≤ 2*cap+10 ∧ a.depth ≤ 2

def Ext (F : CNF σ) (cap cost : ℕ) (l out : Script p σ) : Prop :=
  ∃ suffix, out = l ++ suffix ∧ Valid F out ∧ suffix.length ≤ cost ∧
    ∀ a ∈ suffix, lineOK cap a

theorem Ext.valid {F : CNF σ} {cap cost : ℕ} {l out : Script p σ}
    (h : Ext F cap cost l out) : Valid F out := by
  obtain ⟨_,_,h,_,_⟩ := h
  exact h

theorem Ext.id {F : CNF σ} {cap : ℕ} {l : Script p σ} (v : Valid F l) :
    Ext F cap 0 l l := by
  refine ⟨[], by simp, v, by simp, ?_⟩
  simp

theorem Ext.seen {F : CNF σ} {cap cost : ℕ} {l out : Script p σ}
    (h : Ext F cap cost l out) {a : Tree p σ} (hs : Seen l a) : Seen out a := by
  obtain ⟨s,rfl,_,_,_⟩ := h
  obtain ⟨t,ht,ht'⟩ := names_mem.mp hs
  exact names_mem.mpr ⟨t,List.mem_append_left _ ht,ht'⟩

theorem Ext.mono {F : CNF σ} {cap k k' : ℕ} {l out : Script p σ}
    (h : Ext F cap k l out) (hk : k ≤ k') : Ext F cap k' l out := by
  obtain ⟨s,hs,hv,hl,hok⟩ := h
  exact ⟨s,hs,hv,hl.trans hk,hok⟩

theorem Ext.trans {F : CNF σ} {cap a b : ℕ} {l mid out : Script p σ}
    (h : Ext F cap a l mid) (h' : Ext F cap b mid out) :
    Ext F cap (a+b) l out := by
  obtain ⟨s,rfl,_,hs,hsok⟩ := h
  obtain ⟨t,rfl,hv,ht,htok⟩ := h'
  refine ⟨s++t,by simp [List.append_assoc],hv,?_,?_⟩
  · simp only [List.length_append]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hsok x hx
    · exact htok x hx

theorem deriveOne {cap : ℕ} {F : CNF σ} {l : Script p σ} {a b : Tree p σ}
    (v : Valid F l) (rule : Step F l a) (hn : a.name = b.name)
    (h : lineOK cap b) : ∃ out, Ext F cap 1 l out ∧ Seen out b := by
  refine ⟨l++[b], ⟨[b],rfl,Valid.append v rule hn,by simp,?_⟩,?_⟩
  · intro x hx
    simpa using (show x ∈ [b] → lineOK cap x by simp_all) hx
  · exact names_mem.mpr ⟨b,by simp,rfl⟩

theorem disName {s t : Script p σ}
    (h : ∀ a, a ∈ s ↔ a ∈ t) : (Tree.dis s).name = (Tree.dis t).name := by
  simp only [Tree.name]
  congr 1
  ext a
  simp only [List.mem_toFinset,List.mem_map]
  exact exists_congr (fun b => and_congr (h b) Iff.rfl)

theorem seenDis {l s t : Script p σ} (h : ∀ a, a ∈ s ↔ a ∈ t)
    (hs : Seen l (.dis s)) : Seen l (.dis t) := by
  unfold Seen at *
  rwa [← disName h]

@[simp] theorem packSingleton (a : Tree p σ) : Tree.pack {a} = a := by
  unfold Tree.pack
  rw [dif_pos (Finset.card_singleton a)]
  have h := (Finset.card_eq_one.mp (Finset.card_singleton a)).choose_spec
  simpa using h.symm

@[simp] theorem nameSingleton (a : Tree p σ) : (Tree.dis [a]).name = a.name := by
  simp [Tree.name]

theorem seenSingleton {l : Script p σ} {a : Tree p σ} :
    Seen l (.dis [a]) ↔ Seen l a := by simp [Seen]

def vars (P : List σ) : Script p σ := P.map Tree.var

@[simp] theorem vars_cons (x : σ) (P : List σ) :
    vars (p:=p) (x::P) = .var x :: vars P := rfl

@[simp] theorem vars_size (P : List σ) : ModTree.size (vars (p:=p) P) = P.length := by
  induction P with
  | nil => rfl
  | cons x P ih => simp [ModTree.size_cons,Tree.size,ih,Nat.add_comm]

@[simp] theorem vars_depth (P : List σ) : ModTree.depth (vars (p:=p) P) = 0 := by
  induction P with
  | nil => rfl
  | cons x P ih => simp [ModTree.depth_cons,Tree.depth,ih]

@[simp] theorem size_append (s t : Script p σ) :
    ModTree.size (s++t) = ModTree.size s+ModTree.size t := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ModTree.size_cons,ih, Nat.add_assoc]

@[simp] theorem depth_append (s t : Script p σ) :
    ModTree.depth (s++t) = max (ModTree.depth s) (ModTree.depth t) := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ModTree.depth_cons,ih,max_assoc]

def test (sign : Bool) (r : ZMod p) (P : List σ) : Tree p σ :=
  if sign then .md r (vars P) else .neg (.md r (vars P))

@[simp] theorem test_true (r : ZMod p) (P : List σ) :
    test true r P = .md r (vars P) := rfl
@[simp] theorem test_false (r : ZMod p) (P : List σ) :
    test false r P = .neg (.md r (vars P)) := rfl

@[simp] theorem mdSize (r : ZMod p) (P : List σ) :
    (Tree.md r (vars P)).size = P.length+1 := by
  rw [Tree.size]
  change (ModTree.size (vars P))+1 = _
  simp
@[simp] theorem mdDepth (r : ZMod p) (P : List σ) :
    (Tree.md r (vars P)).depth = 1 := by
  rw [Tree.depth]
  change ModTree.depth (vars P)+1 = _
  simp

theorem testSize (s : Bool) (r : ZMod p) (P : List σ) :
    (test s r P).size ≤ P.length+2 := by
  cases s <;> simp [Tree.size]
theorem testDepth (s : Bool) (r : ZMod p) (P : List σ) :
    (test s r P).depth = 1 := by
  cases s <;> simp [Tree.depth]

def guard (x : σ) (s : Bool) (r : ZMod p) (P : List σ) : Tree p σ :=
  .dis [.neg (.var x),test s r P]

theorem guardOK {cap : ℕ} (x : σ) (s : Bool) (r : ZMod p) (P : List σ)
    (hP : P.length ≤ cap) : lineOK cap (guard x s r P) := by
  have h := testSize s r P
  simp only [lineOK,guard,Tree.size,Tree.depth,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.foldr_cons,List.foldr_nil,testDepth]
  constructor <;> omega

def pairClause (x y : σ) : Finset (Lit σ) := {(x,false),(y,false)}

def totalClause (H : List σ) : Finset (Lit σ) := (H.map (fun x => (x,true))).toFinset

theorem pairName (x y : σ) :
    (Tree.clause (p:=p) (pairClause x y)).name =
      (Tree.dis [.neg (.var x),.neg (.var y)]).name := by
  apply disName
  intro a
  simp [Tree.clause,pairClause,Tree.lit]
  aesop

theorem totalName (H : List σ) :
    (Tree.clause (p:=p) (totalClause H)).name = (Tree.dis (vars H)).name := by
  apply disName
  intro a
  simp [Tree.clause,totalClause,vars,Tree.lit]

theorem pairOK (cap : ℕ) (x y : σ) :
    lineOK cap (Tree.dis (p:=p) [.neg (.var x),.neg (.var y)]) := by
  norm_num [lineOK,Tree.size,Tree.depth]

theorem derivePair {F : CNF σ} {cap : ℕ} {l : Script p σ} {x y : σ}
    (v : Valid F l) (h : pairClause x y ∈ F) :
    ∃ out, Ext F cap 1 l out ∧ Seen out (.dis [.neg (.var x),.neg (.var y)]) :=
  deriveOne v (Step.hyp h) (pairName x y) (pairOK cap x y)

theorem deriveGuard {F : CNF σ} {cap : ℕ} {l : Script p σ}
    (v : Valid F l) {x : σ} {s : Bool} {r : ZMod p} {P : List σ}
    (hP : P.length ≤ cap) (h : Seen l (test s r P)) :
    ∃ out, Ext F cap 1 l out ∧ Seen out (guard x s r P) := by
  apply deriveOne v (Step.weaken (.neg (.var x)) h) _ (guardOK x s r P hP)
  apply disName
  intro a
  simp [guard,Tree.either,or_comm]

theorem testOK {cap : ℕ} (s : Bool) (r : ZMod p) (P : List σ)
    (hP : P.length ≤ cap) : lineOK cap (test s r P) :=
  ⟨by have := testSize s r P; omega, by simp [testDepth]⟩

theorem clauseTargetOK {cap : ℕ} (H P : List σ) (s : Bool) (r : ZMod p)
    (h : H.length+P.length ≤ 2*cap) :
    lineOK cap (Tree.dis (vars H ++ [test s r P])) := by
  have hsize := testSize s r P
  simp only [lineOK,Tree.size,Tree.depth]
  change ModTree.size (vars H ++ [test s r P])+1 ≤ 2*cap+10 ∧
    ModTree.depth (vars H ++ [test s r P])+1 ≤ 2
  simp only [size_append,depth_append,vars_size,vars_depth,ModTree.size_cons,ModTree.size_nil,
    ModTree.depth_cons,ModTree.depth_nil,testDepth,max_self,max_zero,zero_add,Nat.zero_le,
    zero_le,max_eq_right]
  constructor <;> omega

theorem rawLowOK {cap : ℕ} (x : σ) (r r' : ZMod p) (P Q : List σ)
    (s t a : Bool) (hP : P.length ≤ cap) (hQ : Q.length ≤ cap) :
    lineOK cap (Tree.dis [(if a then .var x else .neg (.var x)),
      test s r P,test t r' Q]) := by
  have hs := testSize s r P
  have ht := testSize t r' Q
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    lineOK,Tree.size,Tree.depth,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.foldr_cons,List.foldr_nil,testDepth] <;> constructor <;> omega

theorem auxGuardOK {cap : ℕ} (x y : σ) (r : ZMod p) (P : List σ)
    (s : Bool) (hP : P.length ≤ cap) :
    lineOK cap (Tree.dis [.neg (.var x),.var y,test s r P]) := by
  have hh := testSize s r P
  simp only [lineOK,Tree.size,Tree.depth,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.foldr_cons,List.foldr_nil,testDepth]
  constructor <;> omega


theorem cutGuardPair {F : CNF σ} {cap : ℕ} {l : Script p σ}
    (v : Valid F l) {x y : σ} {s : Bool} {r : ZMod p} {P : List σ}
    (hP : P.length ≤ cap)
    (hp : pairClause x y ∈ F)
    (hg : Seen l (.dis [.neg (.var x),.var y,test s r P])) :
    ∃ out, Ext F cap 2 l out ∧ Seen out (guard x s r P) := by
  obtain ⟨l1,e1,hpair⟩ := derivePair (cap:=cap) v hp
  have h1 : Seen l1 (.dis [Tree.var y,.neg (.var x),test s r P]) := by
    apply seenDis _ (e1.seen hg)
    intro a
    simp [or_comm,or_left_comm,or_assoc]
  have h2 : Seen l1 (.dis [.neg (.var y),.neg (.var x)]) := by
    apply seenDis _ hpair
    intro a
    simp [or_comm]
  have hn : (Tree.dis [.neg (.var x),test s r P,.neg (.var x)]).name =
      (guard x s r P).name := by
    apply disName
    intro a
    simp [guard,or_comm,or_left_comm,or_assoc]
  obtain ⟨l2,e2,hs⟩ := deriveOne e1.valid (Step.cut h1 h2) hn (guardOK x s r P hP)
  exact ⟨l2,by simpa using e1.trans e2,hs⟩

theorem guardStep {F : CNF σ} {cap : ℕ} {l : Script p σ}
    (v : Valid F l) (x y : σ) (s : Bool) (r : ZMod p) (P : List σ)
    (hP : P.length+1 ≤ cap)
    (hpair : y ≠ x → pairClause x y ∈ F)
    (hg : Seen l (guard x s r P)) :
    ∃ out, Ext F cap 4 l out ∧
      Seen out (guard x s (r+(if y=x then 1 else 0)) (y::P)) := by
  have hp : P.length ≤ cap := by omega
  have hq : (y::P).length ≤ cap := by simpa using hP
  by_cases hy : y = x
  · subst y
    simp only [ite_true]
    have hre : r+1-1 = r := by simp
    cases s
    · have hOK : lineOK cap (Tree.dis [.neg (.var x),
          .neg (.md (r+1) (.var x::vars P)),.md r (vars P)]) := by
        simpa [test] using rawLowOK (cap:=cap) x (r+1) r (x::P) P false true false hq hp
      have hname : (Tree.dis [.neg (.var x),.neg (.md (r+1) (.var x::vars P)),
          .md (r+1-1) (vars P)]).name =
          (Tree.dis [.neg (.var x),.neg (.md (r+1) (.var x::vars P)),
          .md r (vars P)]).name := by rw [hre]
      obtain ⟨l1,e1,ha⟩ := deriveOne v (Step.low3 (r+1) (vars P) (.var x)) hname hOK
      have h1 : Seen l1 (.dis [.md r (vars P),.neg (.var x),
          .neg (.md (r+1) (.var x::vars P))]) := by
        apply seenDis _ ha
        intro a
        simp [or_comm,or_left_comm,or_assoc]
      have h2 : Seen l1 (.dis [.neg (.md r (vars P)),.neg (.var x)]) := by
        apply seenDis _ (e1.seen hg)
        intro a
        simp [guard,or_comm]
      have hn : (Tree.dis [.neg (.var x),.neg (.md (r+1) (.var x::vars P)),
          .neg (.var x)]).name = (guard x false (r+1) (x::P)).name := by
        apply disName
        intro a
        simp [guard,or_comm,or_left_comm,or_assoc]
      obtain ⟨l2,e2,hs⟩ := deriveOne e1.valid (Step.cut h1 h2) hn
        (guardOK x false (r+1) (x::P) hq)
      exact ⟨l2,(e1.trans e2).mono (by omega),hs⟩
    · have hOK : lineOK cap (Tree.dis [.neg (.var x),
          .md (r+1) (.var x::vars P),.neg (.md r (vars P))]) := by
        simpa [test] using rawLowOK (cap:=cap) x (r+1) r (x::P) P true false false hq hp
      have hname : (Tree.dis [.neg (.var x),.md (r+1) (.var x::vars P),
          .neg (.md (r+1-1) (vars P))]).name =
          (Tree.dis [.neg (.var x),.md (r+1) (.var x::vars P),
          .neg (.md r (vars P))]).name := by rw [hre]
      obtain ⟨l1,e1,ha⟩ := deriveOne v (Step.low4 (r+1) (vars P) (.var x)) hname hOK
      have h1 : Seen l1 (.dis [.md r (vars P),.neg (.var x)]) := by
        apply seenDis _ (e1.seen hg)
        intro a
        simp [guard,or_comm]
      have h2 : Seen l1 (.dis [.neg (.md r (vars P)),.neg (.var x),
          .md (r+1) (.var x::vars P)]) := by
        apply seenDis _ ha
        intro a
        simp [or_comm,or_left_comm,or_assoc]
      have hn : (Tree.dis [.neg (.var x),.neg (.var x),
          .md (r+1) (.var x::vars P)]).name = (guard x true (r+1) (x::P)).name := by
        apply disName
        intro a
        simp [guard,or_comm,or_left_comm,or_assoc]
      obtain ⟨l2,e2,hs⟩ := deriveOne e1.valid (Step.cut h1 h2) hn
        (guardOK x true (r+1) (x::P) hq)
      exact ⟨l2,(e1.trans e2).mono (by omega),hs⟩
  · simp only [if_neg hy,add_zero]
    cases s
    · have hOK : lineOK cap (Tree.dis [.var y,.md r (vars P),.neg (.md r (.var y::vars P))]) := by
        simpa [test] using rawLowOK (cap:=cap) y r r P (y::P) true false true hp hq
      obtain ⟨l1,e1,ha⟩ := deriveOne v (Step.low1 r (vars P) (.var y)) rfl hOK
      have h1 : Seen l1 (.dis [.md r (vars P),.var y,.neg (.md r (.var y::vars P))]) := by
        apply seenDis _ ha
        intro a
        simp [or_comm,or_left_comm,or_assoc]
      have h2 : Seen l1 (.dis [.neg (.md r (vars P)),.neg (.var x)]) := by
        apply seenDis _ (e1.seen hg)
        intro a
        simp [guard,or_comm]
      have hn : (Tree.dis [.var y,.neg (.md r (.var y::vars P)),.neg (.var x)]).name =
          (Tree.dis [.neg (.var x),.var y,test false r (y::P)]).name := by
        apply disName
        intro a
        simp [or_comm,or_left_comm,or_assoc]
      obtain ⟨l2,e2,hs⟩ := deriveOne e1.valid (Step.cut h1 h2) hn
        (auxGuardOK x y r (y::P) false hq)
      obtain ⟨l3,e3,ht⟩ := cutGuardPair e2.valid hq (hpair hy) hs
      exact ⟨l3,by simpa using (e1.trans e2).trans e3,ht⟩
    · have hOK : lineOK cap (Tree.dis [.var y,.neg (.md r (vars P)),.md r (.var y::vars P)]) := by
        simpa [test] using rawLowOK (cap:=cap) y r r P (y::P) false true true hp hq
      obtain ⟨l1,e1,ha⟩ := deriveOne v (Step.low2 r (vars P) (.var y)) rfl hOK
      have h1 : Seen l1 (.dis [.md r (vars P),.neg (.var x)]) := by
        apply seenDis _ (e1.seen hg)
        intro a
        simp [guard,or_comm]
      have h2 : Seen l1 (.dis [.neg (.md r (vars P)),.var y,.md r (.var y::vars P)]) := by
        apply seenDis _ ha
        intro a
        simp [or_comm,or_left_comm,or_assoc]
      obtain ⟨l2,e2,hs⟩ := deriveOne e1.valid (Step.cut h1 h2) rfl
        (auxGuardOK x y r (y::P) true hq)
      obtain ⟨l3,e3,ht⟩ := cutGuardPair (s:=true) (r:=r) e2.valid hq (hpair hy) hs
      exact ⟨l3,by simpa using (e1.trans e2).trans e3,ht⟩

theorem guardTraverse {F : CNF σ} {cap : ℕ} (H : List σ) (hn : H.Nodup)
    (x : σ) (s : Bool) (r : ZMod p) (P : List σ) (l : Script p σ)
    (v : Valid F l) (hP : P.length + H.length ≤ cap)
    (hpair : ∀ y ∈ H, y ≠ x → pairClause x y ∈ F)
    (hg : Seen l (guard x s r P)) :
    ∃ out, Ext F cap (4*H.length) l out ∧
      Seen out (guard x s (r+(if x ∈ H then 1 else 0)) (H.reverse++P)) := by
  induction H generalizing r P l with
  | nil =>
    simpa using (show ∃ out, Ext F cap 0 l out ∧ Seen out (guard x s r P) from
      ⟨l,Ext.id v,hg⟩)
  | cons y H ih =>
    have hnd := List.nodup_cons.mp hn
    have hp : P.length+1 ≤ cap := by simp at hP; omega
    obtain ⟨l1,e1,hs⟩ := guardStep v x y s r P hp (fun hy => hpair y (by simp) hy) hg
    have hlen : (y::P).length+H.length ≤ cap := by simp at *; omega
    obtain ⟨l2,e2,ht⟩ := ih hnd.2 (r+(if y=x then 1 else 0)) (y::P) l1 e1.valid hlen
      (fun z hz hzx => hpair z (by simp [hz]) hzx) hs
    have hr : r+(if y=x then 1 else 0)+(if x ∈ H then 1 else 0) =
        r+(if x ∈ y::H then 1 else 0) := by
      by_cases hy : y=x
      · subst y
        simp [hnd.1]
      · by_cases hx : x ∈ H <;> simp [hy,Ne.symm hy,hx]
    have hlist : H.reverse++(y::P) = (y::H).reverse++P := by
      simp [List.reverse_cons,List.append_assoc]
    rw [hr,hlist] at ht
    exact ⟨l2,(e1.trans e2).mono (by simp; omega),ht⟩



theorem completeCut {F : CNF σ} {cap : ℕ} {l : Script p σ} {H P : List σ}
    (v : Valid F l) (x : σ) (s : Bool) (r : ZMod p)
    (hC : H.length + P.length ≤ 2*cap)
    (h1 : Seen l (.dis (vars (x::H) ++ [test s r P])))
    (h2 : Seen l (guard x s r P)) :
    ∃ out, Ext F cap 1 l out ∧ Seen out (.dis (vars H ++ [test s r P])) := by
  have h1' : Seen l (.dis (.var x :: (vars H ++ [test s r P]))) := h1
  have h2' : Seen l (.dis [.neg (.var x),test s r P]) := h2
  have hn : (Tree.dis ((vars H ++ [test s r P]) ++ [test s r P])).name =
      (Tree.dis (vars H ++ [test s r P])).name := by
    apply disName
    intro a
    simp [or_comm,or_left_comm,or_assoc]
  exact deriveOne v (Step.cut h1' h2') hn (clauseTargetOK H P s r hC)

theorem deriveAllCuts {F : CNF σ} {cap : ℕ} (H : List σ) (hn : H.Nodup)
    (P : List σ) (s : Bool) (r : ZMod p)
    (hP : P.length+H.length ≤ cap)
    (hpair : ∀ x ∈ H, ∀ y ∈ H, y ≠ x → pairClause x y ∈ F)
    (W : List σ) (hW : ∀ x ∈ W, x ∈ H) (hWlen : W.length ≤ H.length)
    (l : Script p σ) (v : Valid F l)
    (hs : Seen l (test s r P))
    (hcl : Seen l (.dis (vars W ++ [test s (r+1) (H.reverse++P)]))) :
    ∃ out, Ext F cap ((4*H.length+2)*W.length) l out ∧
      Seen out (test s (r+1) (H.reverse++P)) := by
  induction W generalizing l with
  | nil =>
    refine ⟨l,by simpa using Ext.id (cap:=cap) v,?_⟩
    apply seenSingleton.mp
    exact hcl
  | cons x W ih =>
    have hx : x ∈ H := hW x (by simp)
    have hplen : P.length ≤ cap := by omega
    obtain ⟨l1,e1,hg⟩ := deriveGuard (x:=x) v hplen hs
    obtain ⟨l2,e2,hg'⟩ := guardTraverse H hn x s r P l1 e1.valid hP
      (hpair x hx) hg
    simp only [if_pos hx] at hg'
    have hcutlim : W.length+(H.reverse++P).length ≤ 2*cap := by
      simp only [List.length_append,List.length_reverse]
      simp at hWlen
      omega
    obtain ⟨l3,e3,hc⟩ := completeCut e2.valid x s (r+1) hcutlim
      (e2.seen (e1.seen hcl)) hg'
    have hw : ∀ y ∈ W, y ∈ H := fun y hy => hW y (by simp [hy])
    have hwl : W.length ≤ H.length := by simp at hWlen; omega
    obtain ⟨l4,e4,ht⟩ := ih hw hwl l3 e3.valid (e3.seen (e2.seen (e1.seen hs))) hc
    exact ⟨l4, ((e1.trans e2).trans e3 |>.trans e4).mono (by simp; ring_nf; omega),ht⟩

theorem completeBlock {F : CNF σ} {cap : ℕ} (H : List σ) (hn : H.Nodup)
    (P : List σ) (s : Bool) (r : ZMod p) (l : Script p σ)
    (v : Valid F l) (hP : P.length+H.length ≤ cap)
    (hpair : ∀ x ∈ H, ∀ y ∈ H, y ≠ x → pairClause x y ∈ F)
    (htotal : totalClause H ∈ F) (hs : Seen l (test s r P)) :
    ∃ out, Ext F cap (2+(4*H.length+2)*H.length) l out ∧
      Seen out (test s (r+1) (H.reverse++P)) := by
  have hOK : lineOK cap (Tree.dis (vars (p:=p) H)) := by
    simp only [lineOK,Tree.size,Tree.depth]
    change ModTree.size (vars H)+1 ≤ 2*cap+10 ∧ ModTree.depth (vars H)+1≤2
    simp
    omega
  obtain ⟨l1,e1,hc⟩ := deriveOne v (Step.hyp htotal) (totalName H) hOK
  have h2 : H.length+(H.reverse++P).length ≤ 2*cap := by
    simp
    omega
  obtain ⟨l2,e2,ht⟩ := deriveOne e1.valid
    (Step.enlarge [test s (r+1) (H.reverse++P)] hc) rfl
    (clauseTargetOK H (H.reverse++P) s (r+1) h2)
  obtain ⟨l3,e3,hf⟩ := deriveAllCuts H hn P s r hP hpair H (fun _ h => h) le_rfl
    l2 e2.valid (e2.seen (e1.seen hs)) ht
  exact ⟨l3,by simpa using (e1.trans e2).trans e3,hf⟩

def blockCost (w : ℕ) : ℕ := 2+(4*w+2)*w

def processed (blocks : List (List σ)) (P : List σ) : List σ :=
  match blocks with
  | [] => P
  | H::T => processed T (H.reverse++P)

theorem processed_length (bs : List (List σ)) (P : List σ) :
    (processed bs P).length = bs.flatten.length+P.length := by
  induction bs generalizing P with
  | nil => simp [processed]
  | cons H T ih =>
    simp [processed,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem processed_perm (bs : List (List σ)) (P : List σ) :
    (processed bs P).Perm (bs.flatten++P) := by
  induction bs generalizing P with
  | nil => simp [processed]
  | cons H T ih =>
    rw [processed,List.flatten_cons]
    exact (ih (H.reverse++P)).trans
      ((List.Perm.append_left T.flatten (List.Perm.append_right P H.reverse_perm)).trans
        (by simpa [List.append_assoc] using List.Perm.append_right P (List.perm_append_comm (l₁:=T.flatten) (l₂:=H))))

theorem deriveBlocks {F : CNF σ} {cap w : ℕ} (blocks : List (List σ))
    (P : List σ) (s : Bool) (r : ZMod p) (l : Script p σ)
    (v : Valid F l) (hP : P.length+blocks.flatten.length ≤ cap)
    (hb : ∀ H ∈ blocks, H.Nodup ∧ H.length ≤ w ∧ totalClause H ∈ F ∧
      ∀ x ∈ H, ∀ y ∈ H, y ≠ x → pairClause x y ∈ F)
    (hs : Seen l (test s r P)) :
    ∃ out, Ext F cap (blocks.length*blockCost w) l out ∧
      Seen out (test s (r+(blocks.length : ZMod p)) (processed blocks P)) := by
  induction blocks generalizing P r l with
  | nil =>
    exact ⟨l,by simpa using Ext.id (cap:=cap) v,by simpa [processed] using hs⟩
  | cons H T ih =>
    obtain ⟨hn, hw,htot,hpair⟩ := hb H (by simp)
    have hlen : P.length+H.length ≤ cap := by simp at hP; omega
    obtain ⟨l1,e1,h1⟩ := completeBlock H hn P s r l v hlen hpair htot hs
    have hlen' : (H.reverse++P).length+T.flatten.length ≤ cap := by
      simp at hP ⊢
      omega
    obtain ⟨l2,e2,h2⟩ := ih (H.reverse++P) (r+1) l1 e1.valid hlen'
      (fun J hJ => hb J (by simp [hJ])) h1
    have hcost : 2+(4*H.length+2)*H.length ≤ blockCost w := by
      unfold blockCost
      gcongr
    have he : r+1+(T.length : ZMod p) = r+((H::T).length : ZMod p) := by
      simp
      ring
    rw [he] at h2
    refine ⟨l2,?_,by simpa [processed] using h2⟩
    apply ((e1.mono hcost).trans e2).mono
    simp [Nat.add_mul,Nat.add_comm]

theorem testPerm {s : Bool} {r : ZMod p} {P Q : List σ} (h : P.Perm Q) :
    (test s r P).name = (test s r Q).name := by
  have h1 : (Tree.md r (vars P)).name = (Tree.md r (vars Q)).name := by
    simp only [Tree.name]
    congr 1
    exact Multiset.coe_eq_coe.mpr ((h.map Tree.var).map Tree.name)
  cases s <;> simp [test,Tree.name,h1]

theorem extFinalBounds {F : CNF σ} {cap cost : ℕ} {l : Script p σ} (h : Ext F cap cost [] l) :
    ModTree.depth l ≤ 2 ∧ ModTree.size l ≤ cost*(2*cap+10) := by
  obtain ⟨t,ht,_,hlen,hok⟩ := h
  simp only [List.nil_append] at ht
  subst l
  constructor
  · exact ModTree.depth_le.mpr (fun a ha => (hok a ha).2)
  · have hs : ∀ u : Script p σ, (∀ a ∈ u, lineOK cap a) →
        ModTree.size u ≤ u.length*(2*cap+10) := by
      intro u
      induction u with
      | nil => simp
      | cons a u ih =>
        intro hu
        have h1 := (hu a (by simp)).1
        have h2 := ih (fun b hb => hu b (by simp [hb]))
        simp only [ModTree.size_cons,List.length_cons,Nat.add_mul,one_mul]
        omega
    exact (hs t hok).trans (Nat.mul_le_mul_right _ hlen)

def rows (m N : ℕ) : List (List (Fin m × Fin N)) :=
  (List.finRange m).map (fun i => (List.finRange N).map (fun a => (i,a)))

def cols (m N : ℕ) : List (List (Fin m × Fin N)) :=
  (List.finRange N).map (fun a => (List.finRange m).map (fun i => (i,a)))

@[simp] theorem rowsLength (m N : ℕ) : (rows m N).length = m := by simp [rows]
@[simp] theorem colsLength (m N : ℕ) : (cols m N).length = N := by simp [cols]

theorem rowsFlatLength (m N : ℕ) : (rows m N).flatten.length = m*N := by
  simp [rows,Function.comp_def,List.map_const,List.sum_replicate]
theorem colsFlatLength (m N : ℕ) : (cols m N).flatten.length = m*N := by
  simp [cols,Function.comp_def,List.map_const,List.sum_replicate,Nat.mul_comm]

theorem rowFlatNodup (m N : ℕ) : (rows m N).flatten.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    apply List.Nodup.map
    · intro a b h
      exact (Prod.mk.inj h).2
    · exact List.nodup_finRange N
  · exact (List.nodup_finRange m).imp (fun {i j} hij => by
      change List.Disjoint ((List.finRange N).map (fun a => (i,a)))
        ((List.finRange N).map (fun a => (j,a)))
      rw [List.disjoint_left]
      intro a hi hj
      simp only [List.mem_map] at hi hj
      obtain ⟨x,_,hx⟩ := hi
      obtain ⟨y,_,hy⟩ := hj
      exact hij ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm))

theorem colFlatNodup (m N : ℕ) : (cols m N).flatten.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    apply List.Nodup.map
    · intro a b h
      exact (Prod.mk.inj h).1
    · exact List.nodup_finRange m
  · exact (List.nodup_finRange N).imp (fun {i j} hij => by
      change List.Disjoint ((List.finRange m).map (fun a => (a,i)))
        ((List.finRange m).map (fun a => (a,j)))
      rw [List.disjoint_left]
      intro a hi hj
      simp only [List.mem_map] at hi hj
      obtain ⟨x,_,hx⟩ := hi
      obtain ⟨y,_,hy⟩ := hj
      exact hij ((congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm))

theorem flatPerm (m N : ℕ) : (rows m N).flatten.Perm (cols m N).flatten := by
  rw [List.perm_ext_iff_of_nodup (rowFlatNodup m N) (colFlatNodup m N)]
  intro a
  simp [rows,cols]



theorem ontoCore {m N B : ℕ} (hm : m=N+B) (hN : 1≤N) (hB : 1≤B)
    (hmod : (B : ZMod p) ≠ 0) (F : CNF (Fin m × Fin N))
    (hrows : ∀ H ∈ rows m N, H.Nodup ∧ H.length ≤ N ∧ totalClause H ∈ F ∧
      ∀ x ∈ H, ∀ y ∈ H, y ≠ x → pairClause x y ∈ F)
    (hcols : ∀ H ∈ cols m N, H.Nodup ∧ H.length ≤ m ∧ totalClause H ∈ F ∧
      ∀ x ∈ H, ∀ y ∈ H, y ≠ x → pairClause x y ∈ F) :
    ∃ l : Script p (Fin m × Fin N), Refutes F l ∧ ModTree.depth l ≤ 2 ∧
      ModTree.size l ≤ ((1+m*blockCost N+1)+N*blockCost m+1)*(2*m*N+10) := by
  let cap := m*N
  have v0 : Valid F ([] : Script p (Fin m × Fin N)) := Valid.nil
  have h0 : ([] : List (Fin m × Fin N)).length ≤ cap := by simp
  obtain ⟨l1,e1,h1⟩ := deriveOne v0 Step.m1 rfl
    (testOK (cap:=cap) true (0:ZMod p) [] h0)
  have hrowCap : ([] : List (Fin m × Fin N)).length+(rows m N).flatten.length ≤ cap := by
    rw [rowsFlatLength]
    simp [cap]
  obtain ⟨l2,e2,h2⟩ := deriveBlocks (w:=N) (rows m N) [] true 0 l1
    e1.valid hrowCap hrows h1
  have h2' : Seen l2 (test true (m : ZMod p) (processed (rows m N) [])) := by
    simpa using h2
  obtain ⟨l3,e3,h3⟩ := deriveOne e2.valid (Step.m2 hmod) rfl
    (testOK (cap:=cap) false (B:ZMod p) [] h0)
  have hcolCap : ([] : List (Fin m × Fin N)).length+(cols m N).flatten.length ≤ cap := by
    rw [colsFlatLength]
    simp [cap]
  obtain ⟨l4,e4,h4⟩ := deriveBlocks (w:=m) (cols m N) [] false (B:ZMod p) l3
    e3.valid hcolCap hcols h3
  have hrs : (B:ZMod p)+(N:ZMod p) = (m:ZMod p) := by
    rw [hm,Nat.cast_add,add_comm]
  have hp : (processed (cols m N) []).Perm (processed (rows m N) []) := by
    have hpp := (processed_perm (cols m N) []).trans
      ((by simpa using (flatPerm m N).symm : ((cols m N).flatten++[]).Perm ((rows m N).flatten++[])).trans
        (processed_perm (rows m N) []).symm)
    exact hpp
  have h4' : Seen l4 (test false (m:ZMod p) (processed (rows m N) [])) := by
    have hh : Seen l4 (test false (m:ZMod p) (processed (cols m N) [])) := by
      simpa [hrs] using h4
    unfold Seen at *
    rwa [← testPerm hp]
  let a := test true (m:ZMod p) (processed (rows m N) [])
  have hpos : Seen l4 (.dis [a]) := seenSingleton.mpr (e4.seen (e3.seen h2'))
  have hneg : Seen l4 (.dis [.neg a]) := seenSingleton.mpr h4'
  let out := l4++[Tree.dis []]
  have hl : Valid F out := Valid.append e4.valid (Step.cut hpos hneg) rfl
  have e5 : Ext F cap 1 l4 out := by
    refine ⟨[.dis []],rfl,hl,by simp,?_⟩
    intro t ht
    have he : t = .dis [] := by simpa using ht
    subst t
    simp [lineOK,Tree.size,Tree.depth]
  have e := (((e1.trans e2).trans e3).trans e4).trans e5
  obtain ⟨hdep,hsize⟩ := extFinalBounds e
  exact ⟨out,⟨hl,⟨l4,rfl⟩⟩,hdep,by simpa [cap,Nat.mul_assoc] using hsize⟩

theorem blockCost_le {w : ℕ} (hw : 1 ≤ w) : blockCost w ≤ 8*w^2 := by
  unfold blockCost
  nlinarith [Nat.mul_le_mul_left w hw]

theorem ontoCostPoly (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ((1+m*blockCost N+1)+N*blockCost m+1)*(2*m*N+10) ≤
      200*m^2*N^2*(m+N) := by
  have h1 : m*blockCost N ≤ m*(8*N^2) := Nat.mul_le_mul_left m (blockCost_le hN)
  have h2 : N*blockCost m ≤ N*(8*m^2) := Nat.mul_le_mul_left N (blockCost_le hm)
  have hmn : 1 ≤ m*N := Nat.mul_pos (by omega) (by omega)
  have hmn2 : 1 ≤ m*N*(m+N) := Nat.mul_pos (by omega) (by omega)
  have h3 : ((1+m*blockCost N+1)+N*blockCost m+1) ≤ 11*m*N*(m+N) := by
    calc
      _ ≤ m*(8*N^2)+N*(8*m^2)+3 := by omega
      _ ≤ 11*m*N*(m+N) := by
        have he : m*(8*N^2)+N*(8*m^2) = 8*(m*N*(m+N)) := by ring
        rw [he]
        nlinarith
  have h4 : 2*m*N+10 ≤ 12*m*N := by nlinarith
  calc
    _ ≤ (11*m*N*(m+N))*(12*m*N) := Nat.mul_le_mul h3 h4
    _ = 132*m^2*N^2*(m+N) := by ring
    _ ≤ _ := by gcongr <;> norm_num


#print axioms ontoCore
#print axioms ontoCostPoly

end FregeOntoUpper

