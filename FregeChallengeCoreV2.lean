module

public import FregeChallenge
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# Additional independently stated Modular Frege paper obligations

This extends the original independent declaration surface, preserving the
eight original endpoints unchanged. It does not import their solutions.
The independent Appendix C statement surface is in
FregeChallengeAppendixC, with the exact original preceding pure stage definitions.
-/

open Classical Finset
noncomputable section

namespace ModFrege
def rate (p t : ℕ) : ℕ := t * (p - 1)
end ModFrege

namespace TheoremP.Graded.D9Assembly
def LC (p : ℕ) : ℕ := 2^40 * (p - 1)
end TheoremP.Graded.D9Assembly

namespace TheoremP.Mobius.Stage
open ModFrege TheoremP.Graded.D9Assembly

abbrev d9η (r p d : ℕ) : ℕ := LC p * (rate p (6*(r+1)))^(d-2)
abbrev d9Δ (r p d : ℕ) : ℕ := LC p * (rate p (6*(r+1)))^(d-1)
abbrev d9b (r p d : ℕ) : ℕ := p ^ Nat.clog p (2^30*(d+1)*d9Δ r p d)
abbrev d9n (r p d : ℕ) : ℕ := 2*(16384*d9b r p d*(d9η r p d)^2)^2
abbrev d9m (r p d K : ℕ) : ℕ := K * (6*(r+1)) * d9n r p d
def copies9 (r p d B : ℕ) := 1 + (B-1) / d9b r p d
def cutoff9 (r p d K B : ℕ) := copies9 r p d B * (2*d9m r p d K)

end TheoremP.Mobius.Stage

namespace PublishedFrege
open ModFrege TheoremP
set_option autoImplicit false
set_option exponentiation.threshold 1024
theorem functionalGrowingDepth (p : ℕ) [Fact p.Prime] (ε C : ℝ)
    (hε : 0 < ε) (hε' : ε < 1/6) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : CNF (Var N), F ⊆ FPHP N →
      ∀ l : ModTree.Script p (Var N), ModTree.Refutes F l →
      (ModTree.size l : ℝ) ≤ (N : ℝ)^C →
      (1/6-ε)*Real.log (N : ℝ)/Real.log (Real.log (N : ℝ)) < (ModTree.depth l : ℝ) := by
  sorry

theorem ontoLogLower {p d B N : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hB : 1 ≤ B) (hN : 1 ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) :
    min (((N : ℝ) / (2^59*(d+1)*p*B))^((↑(5*d-4) : ℝ)⁻¹))
        ((((p^(padicValNat p B) : ℕ) : ℝ) / (2^30*(d+1)))^((d : ℝ)⁻¹)) /
        (6*((p : ℝ)-1)) - 2 < Real.logb 2 (ModTree.size l) := by
  sorry

theorem forestLog {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / (A p d : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.forest l).card := by
  sorry

theorem ontoUpper {p N B : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (hB : 1 ≤ B) (hdiv : ¬ p ∣ B) :
    ∃ l : ModTree.Script p (Fin (N+B) × Fin N),
      ModTree.Refutes (ontoFPHP (Fin (N+B)) (Fin N)) l ∧
      ModTree.depth l ≤ 2 ∧ ModTree.size l ≤ 200*(N+B)^2*N^2*((N+B)+N) := by
  sorry

theorem boardBound {p d r B N : ℕ} [Fact p.Prime] (hd : 2≤d) (_hB : 1≤B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l≤d)
    (hN : TheoremP.Mobius.Stage.cutoff9 r p d (2^162) B≤N)
    (hsmall : (ModTree.forest l).card≤2^r) : ¬ ModTree.Refutes F l := by
  sorry

theorem ontoUpperOne {p N : ℕ} [Fact p.Prime] (hN : 1≤N) :
    ∃ l : ModTree.Script p (Fin (N+1) × Fin N),
      ModTree.Refutes (ontoFPHP (Fin (N+1)) (Fin N)) l ∧
      ModTree.depth l≤2 ∧ ModTree.size l≤2400*N^5 := by
  sorry

end PublishedFrege

namespace PublishedParityComparison
open ModFrege ModTree
open ModTree.Tree
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {σ : Type}

/-!
Explicit-cedent syntax from Izgarshev, Zenodo 25365736, §2.1--2.3.
Input mismatches are primitive and translate to signed variable literals.
The empty outer cedent and every singleton outer cedent are retained as
written disjunction nodes. The reference relation gives explicit swaps,
contractions and congruences; no semantic equivalence-substitution rule.
-/
inductive PTree (σ : Type)
  | var (x : σ)
  | extra (i : ℕ)
  | mismatch (x : σ) (bit : Bool)
  | neg (a : PTree σ)
  | dis (l : List (PTree σ))
  | par (r : Bool) (l : List (PTree σ))

abbrev Cedent (σ : Type) := List (PTree σ)
abbrev PScript (σ : Type) := List (Cedent σ)

def residue (b : Bool) : ZMod 2 := if b then 1 else 0

def tr : PTree σ → Tree 2 σ
  | .var x => .var x
  | .extra i => .extra i
  | .mismatch x b => if b then .neg (.var x) else .var x
  | .neg a => .neg (tr a)
  | .dis l => .dis (l.map tr)
  | .par r l => .md (residue r) (l.map tr)

def PTree.size : PTree σ → ℕ
  | .var _ | .extra _ | .mismatch _ _ => 1
  | .neg a => a.size+1
  | .dis l | .par _ l => (l.map PTree.size).sum+1

def PTree.depth : PTree σ → ℕ
  | .var _ | .extra _ | .mismatch _ _ => 0
  | .neg a => a.depth
  | .dis l | .par _ l => (l.map PTree.depth).foldr max 0+1

def cSize (c : Cedent σ) : ℕ := (PTree.dis c).size
def cDepth (c : Cedent σ) : ℕ := (PTree.dis c).depth
def pSize (s : PScript σ) : ℕ := (s.map cSize).sum
def pDepth (s : PScript σ) : ℕ := (s.map cDepth).foldr max 0

def trC (c : Cedent σ) : Tree 2 σ := tr (.dis c)
def trS (s : PScript σ) : Script 2 σ := s.map trC

/-- Canonical syntactic reference equivalence generated by the permitted
set and multiset conventions, not general logical equivalence. -/
inductive Same : PTree σ → PTree σ → Prop
  | refl (a) : Same a a
  | symm {a b} : Same a b → Same b a
  | trans {a b c} : Same a b → Same b c → Same a c
  | neg {a b} : Same a b → Same (.neg a) (.neg b)
  | disPerm {s t} : List.Perm s t → Same (.dis s) (.dis t)
  | disContract (a : PTree σ) (s : Cedent σ) : Same (.dis (a::a::s)) (.dis (a::s))
  | disSingleton (a : PTree σ) : Same (.dis [a]) a
  | disCongr {a b} (s t : Cedent σ) : Same a b →
      Same (.dis (s++a::t)) (.dis (s++b::t))
  | parPerm (r : Bool) {s t : Cedent σ} : List.Perm s t → Same (.par r s) (.par r t)
  | parCongr (r : Bool) {a b} (s t : Cedent σ) : Same a b →
      Same (.par r (s++a::t)) (.par r (s++b::t))

def seen (l : PScript σ) (a : PTree σ) : Prop :=
  ∃ c ∈ l, Same (.dis c) a

def plit (l : Lit σ) : PTree σ := if l.2 then .var l.1 else .neg (.var l.1)
def pmismatch (l : Lit σ) : PTree σ := .mismatch l.1 (!l.2)

inductive Step (F : CNF σ) (pre : PScript σ) : Cedent σ → Prop
  | hyp {C} : C ∈ F → Step F pre (C.toList.map plit)
  | hypMismatch {C} : C ∈ F → Step F pre (C.toList.map pmismatch)
  | weaken {a} (b : PTree σ) : seen pre a → Step F pre [a,b]
  | enlarge {s} (t : Cedent σ) : seen pre (.dis s) → Step F pre (s++t)
  | cut {a s t} : seen pre (.dis (a::s)) → seen pre (.dis ((.neg a)::t)) → Step F pre (s++t)
  | merge {s t} : seen pre (.dis ((.dis s)::t)) → Step F pre (s++t)
  | nest {s t} : seen pre (.dis (s++t)) → Step F pre ((.dis s)::t)
  | em (a : PTree σ) : Step F pre [a,.neg a]
  | m0 : Step F pre [.par false []]
  | m1 : Step F pre [.neg (.par true [])]
  | low1 (r : Bool) (A : Cedent σ) (B : PTree σ) :
      Step F pre [B,.par r A,.neg (.par r (A++[B]))]
  | low2 (r : Bool) (A : Cedent σ) (B : PTree σ) :
      Step F pre [B,.neg (.par r A),.par r (A++[B])]
  | low3 (r : Bool) (A : Cedent σ) (B : PTree σ) :
      Step F pre [.neg B,.par (!r) A,.neg (.par r (A++[B]))]
  | low4 (r : Bool) (A : Cedent σ) (B : PTree σ) :
      Step F pre [.neg B,.neg (.par (!r) A),.par r (A++[B])]

inductive Valid (F : CNF σ) : PScript σ → Prop
  | nil : Valid F []
  | append {pre c c'} : Valid F pre → Step F pre c → Same (.dis c) (.dis c') →
      Valid F (pre++[c'])

def Refutes (F : CNF σ) (s : PScript σ) : Prop :=
  Valid F s ∧ ∃ pre, s = pre++[[]]

theorem parityTransfer {F : CNF σ} {s : PScript σ} (h : Refutes F s) :
    ∃ l : ModTree.Script 2 σ, ModTree.Refutes F l ∧ ModTree.depth l = pDepth s ∧
      ModTree.size l ≤ 2*pSize s := by
  sorry

end PublishedParityComparison

