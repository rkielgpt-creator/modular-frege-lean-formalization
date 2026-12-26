module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! The complete canonical independent Challenge for the published Frege paper.
The following four declaration bodies are retained verbatim, in their former
import order. Each body is isolated in a fresh section, as in its original
standalone module. No project-local imports are needed. -/
section FregeCanonicalPart1
/-!
# Written-size lower bounds for prime-modular Frege refutations of pigeonhole formulas
This independent statement surface spells out the calculus in §2 of Ryan
Kielhorn, "A depth-size tradeoff for modular Frege refutations of the
pigeonhole principle" (Zenodo, 23 December 2026,
https://doi.org/10.5281/zenodo.25571704).
The syntax conventions and declaration interface follow M. Xiao's
AC0P-Frege development at revision 28f4fcd20026866803f4dd465e23a21c1c88f4e0.
Only the mathematical statement interface is specified here. The solution
uses an independent local implementation, without an upstream proof dependency.
-/
noncomputable section
open Classical Finset
namespace ModFrege
abbrev Lit (σ : Type) := σ × Bool
abbrev CNF (σ : Type) := Set (Finset (Lit σ))
end ModFrege
namespace ModTree
open ModFrege
/-- Ordered formula trees before any sharing or naming. -/
inductive Tree (p : ℕ) (σ : Type)
  | var (x : σ)
  | extra (n : ℕ)
  | neg (a : Tree p σ)
  | dis (l : List (Tree p σ))
  | md (r : ZMod p) (l : List (Tree p σ))
abbrev Script (p : ℕ) (σ : Type) := List (Tree p σ)
variable {p : ℕ} {σ : Type}
namespace Tree
/-- Charge every written node, including negations and repeated arguments. -/
def size : Tree p σ → ℕ
  | .var _ | .extra _ => 1
  | .neg a => size a + 1
  | .dis l | .md _ l => (l.map size).sum + 1
/-- Only disjunction and modular gates increase depth. -/
def depth : Tree p σ → ℕ
  | .var _ | .extra _ => 0
  | .neg a => depth a
  | .dis l | .md _ l => (l.map depth).foldr max 0 + 1
/-- A disjunction name forgets order and repetitions, and collapses a singleton. -/
def pack (s : Finset (Tree p σ)) :=
  if h : s.card = 1 then (Finset.card_eq_one.mp h).choose else .dis s.toList
/-- A modular gate name keeps its residue and its multiplicities. -/
def modName (r : ZMod p) (s : Multiset (Tree p σ)) := Tree.md r s.toList
def name : Tree p σ → Tree p σ
  | .var x => .var x
  | .extra i => .extra i
  | .neg t => .neg (name t)
  | .dis ts => pack (ts.map name).toFinset
  | .md r ts => modName r (ts.map name)
/-- A clause is an unbounded disjunction of literals. -/
def lit (l : Lit σ) : Tree p σ := if l.2 then .var l.1 else .neg (.var l.1)
def clause (C : Finset (Lit σ)) : Tree p σ := .dis (C.toList.map lit)
/-- Connective abbreviations, with no implicit reassociation. -/
def either (a b : Tree p σ) := dis [a,b]
def both (a b : Tree p σ) := neg (either (neg a) (neg b))
def equivalence (a b : Tree p σ) := both (either (neg a) b) (either a (neg b))
def recurrence (r : ZMod p) (l : Script p σ) (B : Tree p σ) :=
  equivalence (.md r (B::l)) (either (both (.md r l) (neg B)) (both (.md (r-1) l) B))
end Tree
/-- Script depth and written size are measured before naming. -/
def size (l : Script p σ) := (l.map Tree.size).sum
def depth (l : Script p σ) := (l.map Tree.depth).foldr max 0
def names (l : Script p σ) := (l.map Tree.name).toFinset
def bag (l : Script p σ) : Multiset (Tree p σ) := l.map Tree.name
open ModTree.Tree
/-- A premise must be a preceding whole line up to its name. -/
def Seen (l : Script p σ) (a : Tree p σ) := a.name ∈ names l
/-- The inference rules of §2, including the four short modular recurrence axioms. -/
inductive Step (F : CNF σ) (l : Script p σ) : Tree p σ → Prop
  | hyp {C} : C ∈ F → Step F l (.clause C)
  | weaken {a} (b : Tree p σ) : Seen l a → Step F l (.either a b)
  | enlarge {s} (t : Script p σ) : Seen l (.dis s) → Step F l (.dis (s ++ t))
  | cut {a s t} : Seen l (.dis (a :: s)) → Seen l (.dis ((neg a) :: t)) →
      Step F l (.dis (s ++ t))
  | merge {s t} : Seen l (.dis ((dis s) :: t)) → Step F l (.dis (s ++ t))
  | nest {s t} : Seen l (.dis (s ++ t)) → Step F l (.dis ((dis s) :: t))
  | em (a) : Step F l (.either a (.neg a))
  | m1 : Step F l (.md 0 [])
  | m2 {r} : r ≠ 0 → Step F l (.neg (.md r []))
  | m3 (r s b) : Step F l (.recurrence r s b)
  | low1 (r s b) : Step F l (.dis [b, .md r s, .neg (.md r (b :: s))])
  | low2 (r s b) : Step F l (.dis [b, .neg (.md r s), .md r (b :: s)])
  | low3 (r s b) : Step F l (.dis [.neg b, .neg (.md r (b :: s)), .md (r-1) s])
  | low4 (r s b) : Step F l (.dis [.neg b, .md r (b :: s), .neg (.md (r-1) s)])
/-- Append one written line, checking a rule and equality of names. -/
inductive Valid (F : CNF σ) : Script p σ → Prop
  | nil : Valid F []
  | append {l a b} : Valid F l → Step F l a → a.name = b.name → Valid F (l ++ [b])
/-- The final written tree must be the empty disjunction. -/
def Refutes (F : CNF σ) (l : Script p σ) : Prop :=
  Valid F l ∧ ∃ pre : Script p σ, l = pre ++ [.dis []]
/- Count the distinct names of all written subtrees, separately from written size. -/
mutual
  def Tree.pool : Tree p σ → Finset (Tree p σ)
    | .var x => {.var x}
    | .extra i => {.extra i}
    | .neg t => insert (.neg t.name) t.pool
    | .dis s => insert (Tree.pack (names s)) (forest s)
    | .md r s => insert (Tree.modName r (bag s)) (forest s)
  def forest : Script p σ → Finset (Tree p σ)
    | [] => ∅
    | f :: s => f.pool ∪ forest s
end
end ModTree
namespace TheoremP
open ModFrege
variable {σ : Type}
/-- All-positive clause on the given finite set of variables. -/
def posClause (T : Finset σ) : Finset (Lit σ) := T.image fun x => (x, true)
abbrev Var (N : ℕ) := Fin (N+1) × Fin N
def pigeonVars {N : ℕ} (i : Fin (N+1)) : Finset (Var N) := univ.image fun a => (i,a)
def negPair {N : ℕ} (x y : Var N) : Finset (Lit (Var N)) := {(x,false),(y,false)}
def pigeonClauses (N : ℕ) : CNF (Var N) := {C | ∃ i, C = posClause (pigeonVars i)}
def holeClauses (N : ℕ) : CNF (Var N) :=
  {C | ∃ i i' a, i ≠ i' ∧ C = negPair (i,a) (i',a)}
def functionalClauses (N : ℕ) : CNF (Var N) :=
  {C | ∃ i a a', a ≠ a' ∧ C = negPair (i,a) (i,a')}
/-- Functional unary pigeonhole formula with N+1 pigeons and N holes. -/
def PHP (N : ℕ) : CNF (Var N) := pigeonClauses N ∪ holeClauses N
def FPHP (N : ℕ) : CNF (Var N) := PHP N ∪ functionalClauses N
variable {P H : Type}
def negPairT (x y : P × H) : Finset (Lit (P × H)) := {(x,false),(y,false)}
/-- Functional unary pigeonhole formula on arbitrary pigeon and hole types. -/
def FPHPT (P H : Type) [Fintype H] : CNF (P × H) :=
  {C | ∃ i, C = posClause (univ.image fun a : H => (i,a))} ∪
  {C | ∃ i i' a, i ≠ i' ∧ C = negPairT (i,a) (i',a)} ∪
  {C | ∃ i a a', a ≠ a' ∧ C = negPairT (i,a) (i,a')}
section Graph
/- Graph-restricted unary pigeonhole formula: only present edges appear in the clauses. -/
variable [Fintype H]
def GPHP (G : P → H → Prop) : CNF (P × H) :=
  {C | ∃ i, C = posClause ((univ.filter (G i)).image fun a => (i,a))} ∪
  {C | ∃ i i' a, i ≠ i' ∧ G i a ∧ G i' a ∧ C = negPairT (i,a) (i',a)}
def GFPHP (G : P → H → Prop) : CNF (P × H) :=
  GPHP G ∪ {C | ∃ i a a', a ≠ a' ∧ G i a ∧ G i a' ∧ C = negPairT (i,a) (i,a')}
end Graph
/-- Add an all-positive clause demanding a pigeon for each hole. -/
def GOnto {L R : Type} [Fintype L] [Fintype R] (G : L → R → Prop) : CNF (L × R) :=
  GFPHP G ∪ {C | ∃ a, C = posClause ((univ.filter (G · a)).image fun i => (i,a))}
def ontoFPHP (P H : Type) [Fintype P] [Fintype H] : CNF (P × H) :=
  GOnto (fun (_ : P) (_ : H) => True)
end TheoremP
namespace TheoremP.Graded
open ModFrege
variable {P H : Type} {m : P → ℕ}
/-- Each pigeon has a finite, possibly different, number of bits. -/
abbrev CodeVar (m : P → ℕ) := (i : P) × Fin (m i)
/-- Each hole has an injectively assigned bit word in every pigeon row. -/
abbrev RowCode (m : P → ℕ) (H : Type) := ∀ i, H ↪ (Fin (m i) → Fin 2)
/-- Literal expressing disagreement with the given word at one bit. -/
def codeLit (i : P) (a : Fin (m i) → Fin 2) (b : Fin (m i)) : Lit (CodeVar m) :=
  (⟨i,b⟩, decide (a b = 0))
def forbidWord (i : P) (a : Fin (m i) → Fin 2) : Finset (Lit (CodeVar m)) :=
  univ.image (codeLit i a)
/-- Forbid unused row words and pairs of row words encoding the same hole. -/
def codedPHP (c : RowCode m H) : CNF (CodeVar m) :=
  {C | (∃ i a, (∀ x, c i x ≠ a) ∧ C = forbidWord i a) ∨
       (∃ i j x, i ≠ j ∧ C = forbidWord i (c i x) ∪ forbidWord j (c j x))}
end TheoremP.Graded
namespace PublishedFrege
open ModFrege TheoremP
set_option autoImplicit false
set_option exponentiation.threshold 1024
/-- The printed constants in Theorems 1.1 and 1.2. -/
abbrev A (p d : ℕ) : ℕ := 2^492 * p^2 * (d+1)^2 * (p-1)^(6*d-4)
abbrev U (p d : ℕ) : ℕ := 2^422 * p * (d+1) * (p-1)^(5*d-4)
/-- The finite logarithmic bound for N+1 pigeons, including arbitrary subfamilies
of the functional unary formula. The written size counts all nodes. -/
theorem functionalLog {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / (A p d : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) := by
  sorry
/-- The uniform exponential bound, in the precise syntactic calculus of §2,
with the constant and threshold quantified before the clause family and proof. -/
theorem functionalUniform (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : CNF (Var N), F ⊆ FPHP N →
      ∀ l : ModTree.Script p (Var N), ModTree.Refutes F l → ModTree.depth l ≤ d →
        (2 : ℝ) ^ (c * (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) := by
  sorry
/-- The two-term finite bound for N+B pigeons in terms of written proof size. -/
theorem writtenSurplus {p d N B : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (_hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    N < A p d * t^(6*d-9) + (B-1)*(U p d * t^(5*d-8)) := by
  sorry
/-- Separate bound for distinct named subtrees, not the number of written lines. -/
theorem forestSurplus {p d N B : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (_hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.forest l).card+1)
    N < A p d * t^(6*d-9) + (B-1)*(U p d * t^(5*d-8)) := by
  sorry
/-- Explicit threshold and constant for the uniform bound. -/
theorem functionalExplicit {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hN : A p d * 24^(6*d-9) ≤ N)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    (2 : ℝ) ^ ((12 * (A p d : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹))⁻¹ *
        (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) := by
  sorry
abbrev paperR (p r : ℕ) : ℕ := 6*(r+1)*(p-1)
abbrev paperC (p d r : ℕ) : ℕ := 2^89*(d+1)^2*p^2*(paperR p r)^(6*d-4)
abbrev paperUnit (p d r : ℕ) : ℕ := 2^59*(d+1)*p*(paperR p r)^(5*d-4)
/-- Proposition 8.1: direct written-size bound for every positive unary surplus. -/
theorem directUnary {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : paperC p d r + (B-1)*paperUnit p d r ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  sorry
/-- The same direct bound for arbitrary per-row injective bit encodings. -/
theorem directCodes {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : paperC p d r + (B-1)*paperUnit p d r ≤ N)
    {m : Fin (N+B) → ℕ} (c : ∀ i, Fin N ↪ (Fin (m i) → Fin 2))
    {F : CNF (TheoremP.Graded.CodeVar m)}
    (hF : F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c)
    (l : ModTree.Script p (TheoremP.Graded.CodeVar m)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  sorry
/-- Direct bound for onto formulas, with an explicit lower bound on the prime-part of B. -/
theorem directOnto {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : B*paperUnit p d r ≤ N)
    (hq : 2^30*(d+1)*(paperR p r)^d ≤ p^(padicValNat p B))
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  sorry
end PublishedFrege
end
end FregeCanonicalPart1
section FregeCanonicalPart2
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


end
end FregeCanonicalPart2

section FregeCanonicalPart3

/-!
# Independent Appendix C mathematical statement interface

These definitions are the published physical matching restriction and
support family, copied from their original mathematical definitions.
The source-query and saturation policies are written literally empty
in the endpoint because the solution additionally proves exact
equality with those original policies for the constructed collection.
The challenge imports no solution module.
-/

open Classical Finset
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace TheoremP.Matching
variable {m n : ℕ}
abbrev E (m n : ℕ) := Fin m × Fin n

/-- A vertex of the board: a row or a column. -/
abbrev Vtx (m n : ℕ) := Fin m ⊕ Fin n

/-- The edge `e` is incident to the vertex `w`. -/
def At (w : Vtx m n) (e : E m n) : Prop :=
  match w with
  | .inl v => e.1 = v
  | .inr c => e.2 = c

/-- A partial matching: two edges share a row iff they share a column. -/
def IsMatching (M : Finset (E m n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ↔ e.2 = f.2)

/-- `w` is free in `M`. -/
def Free (M : Finset (E m n)) (w : Vtx m n) : Prop := ∀ e ∈ M, ¬ At w e

def edgesAt (w : Vtx m n) : Finset (E m n) := univ.filter (At w)

end TheoremP.Matching

namespace TheoremP.Mobius
open Matching
variable {m n a b : ℕ}
structure Restriction (a b m n : ℕ) where
  fixed : Finset (E a b)
  valid : IsMatching fixed
  row : Fin m ↪ Fin a
  col : Fin n ↪ Fin b
  row_free : ∀ i, Free fixed (.inl (row i))
  col_free : ∀ j, Free fixed (.inr (col j))
  rows : ∀ i, Free fixed (.inl i) → ∃ i', row i' = i
  cols : ∀ j, Free fixed (.inr j) → ∃ j', col j' = j

namespace Restriction
variable (r : Restriction a b m n)

def edge := r.row.prodMap r.col
def vertex := r.row.sumMap r.col
def extend (M : Finset (E m n)) := r.fixed ∪ M.map r.edge

def residual (J : Finset (E a b)) := J.preimage r.edge r.edge.injective.injOn
def heavy (H : Finset (Vtx a b)) := H.preimage r.vertex r.vertex.injective.injOn

end Restriction
end TheoremP.Mobius

namespace TheoremP.Light
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def nbr (G : Finset (α × β)) (x : α) (Y : Finset β) : Finset β := Y.filter fun y => (x, y) ∈ G

/-- The neighbours of the column `y` in `X`. -/
def nbc (G : Finset (α × β)) (y : β) (X : Finset α) : Finset α := X.filter fun x => (x, y) ∈ G

end TheoremP.Light

namespace TheoremP.Light.Classes
open TheoremP.Light
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def heavy (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset α :=
  X.filter fun x => θ < ((nbr J x Y).card : ℝ)

def tr (J : Finset (α × β)) : Finset (β × α) := J.map (Equiv.prodComm α β).toEmbedding

def heavyCol (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset β :=
  heavy (tr J) Y X θ

end TheoremP.Light.Classes

namespace TheoremP.Mobius
open Matching
inductive TTree (m n : ℕ) (α : Type) : Type
  | leaf : α → TTree m n α
  | dead : TTree m n α
  | test : E m n → TTree m n α → TTree m n α → TTree m n α
  | star : Vtx m n → (E m n → TTree m n α) → TTree m n α
  | force : E m n → TTree m n α → TTree m n α
  | absent : E m n → TTree m n α → TTree m n α
  | cut : TTree m n α → TTree m n α

end TheoremP.Mobius

namespace TheoremP.Mobius.Stage
open Matching
variable {m n : ℕ}
structure Term (m n : ℕ) where
  H : Finset (Vtx m n)
  A : Vtx m n → Finset (E m n)
  C : Finset (E m n)

/-- One recorded step of a path (for the decoder, item 2). -/
inductive Step (m n : ℕ)
  | commit (e : E m n)                   -- step 1, forced latent `E` edge
  | star (w : Vtx m n) (e : E m n)       -- star answer `e` at centre `w` (class query)
  | sat (w : Vtx m n) (e : E m n)        -- saturation answer
  | present (e : E m n)                  -- sequential test, present
  | absent (e : E m n)                   -- sequential test, absent (or recorded absent)
  | force (e : E m n)                    -- sequential test, forced present (`E` edge)
  | cut (P B : Finset (E m n))           -- block end, snapshot of the path state
  | stage (j : ℕ)                        -- start of an ordinary stage on candidate `j`

structure State (m n : ℕ) where
  P : Finset (E m n)
  B : Finset (E m n)
  stage : ℕ
  processed : List (Term m n)
  log : List (Step m n)

/-- Leaf labels. -/
inductive Outcome
  | success (j : ℕ)   -- index of the first successful term
  | failure           -- no candidate
  | cutoff            -- `|P| ≥ k` (value zero after the cut)
  | exhausted         -- out of fuel (never reached for fuel ≥ k+1, §Tree)
  | discarded         -- a star answer meeting `B` (zero below `k`; higher terms are tails)

/-- Leaves carry the outcome and the full path state (with its log). -/
abbrev Label (m n : ℕ) := Outcome × State m n

def Conflicts (e : E m n) (M : Finset (E m n)) : Prop :=
  ∃ f ∈ M, f ≠ e ∧ ∃ w, At w e ∧ At w f

/-- A vertex is free for `P` if no edge of `P` covers it. -/
def FreeV (P : Finset (E m n)) (w : Vtx m n) : Prop := ∀ e ∈ P, ¬ At w e

/-- Revealed bit of a discovered `E` edge, for the fixed `U`. -/
def bitZero (Eset U : Finset (E m n)) (st : State m n) (e : E m n) : Prop :=
  e ∈ st.P ∧ e ∈ Eset ∧ e ∉ U

/-- The covering `E` edges of `H(J)`: edges of `E` at a vertex of `H` that are allowed. -/
def covering (Eset : Finset (E m n)) (J : Term m n) : Finset (E m n) :=
  Eset.filter fun e => ∃ w ∈ J.H, At w e ∧ e ∈ J.A w

/-- Eligibility of a term (§Tree, the three bullets). -/
def Eligible (Eset U : Finset (E m n)) (st : State m n) (J : Term m n) : Prop :=
  (∀ w ∈ J.H, ∃ e ∈ Eset, At w e ∧ e ∈ J.A w) ∧
  (∀ e ∈ covering Eset J, ¬ bitZero Eset U st e) ∧
  Disjoint J.C st.P

/-- The first eligible term, with its index. -/
def candidate (Eset U : Finset (E m n)) (st : State m n) :
    List (Term m n) → ℕ → Option (ℕ × Term m n)
  | [], _ => none
  | J :: Js, i => if Eligible Eset U st J then some (i, J) else candidate Eset U st Js (i+1)

/-- Still enabled and unhit after the stage (step 4). -/
def Decided (Eset U : Finset (E m n)) (st : State m n) (J : Term m n) : Prop :=
  Eligible Eset U st J ∧ ∀ w ∈ J.H, ∃ e ∈ st.P ∩ U, At w e ∧ e ∈ J.A w

variable (Eset U : Finset (E m n)) (k : ℕ)

/-- Step 1, commitment block: force every latent covering `E` edge. -/
def commit : List (E m n) → State m n → (State m n → TTree m n (Label m n)) → TTree m n (Label m n)
  | [], st, K => K st
  | e :: es, st, K =>
    if e ∈ st.P then commit es st K
    else .force e (commit es { st with P := insert e st.P, log := .commit e :: st.log } K)

/-- Step 2 (and saturation), a block of sequential stars at the selected free vertices.
Answers incompatible with `P ∪ E` are `dead`; answers meeting `B` are cut into a
`discarded` leaf. -/
def starBlock (isSat : Bool) : List (Vtx m n) → State m n →
    (State m n → TTree m n (Label m n)) → TTree m n (Label m n)
  | [], st, K => K st
  | w :: ws, st, K =>
    if FreeV st.P w then
      .star w fun e =>
        let s : Step m n := if isSat then Step.sat w e else Step.star w e
        let st' : State m n := { st with P := insert e st.P, log := s :: st.log }
        if At w e ∧ ¬ Conflicts e (st.P ∪ Eset) then
          if e ∈ st.B then .cut (.leaf (.discarded, st'))
          else starBlock isSat ws st' K
        else .dead
    else starBlock isSat ws st K

/-- Step 3, sequential tests of the remaining free edges of `C(J)`. -/
def testBlock : List (E m n) → State m n → (State m n → TTree m n (Label m n)) →
    TTree m n (Label m n)
  | [], st, K => K st
  | e :: es, st, K =>
    -- each sequential test is its own block: cut (and cutoff check) after it, so the block
    -- height stays 1 although a stage may test up to `cn` edges (referee, PR 746 §3)
    let next : State m n → TTree m n (Label m n) := fun st' =>
      let st'' : State m n := { st' with log := .cut st'.P st'.B :: st'.log }
      .cut (if k ≤ st'.P.card then .leaf (.cutoff, st'') else testBlock es st'' K)
    if e ∈ st.P ∨ e ∈ st.B then testBlock es st K
    else if e ∈ Eset then
      .force e (next { st with P := insert e st.P, log := .force e :: st.log })
    else if Conflicts e (st.P ∪ Eset) then
      .absent e (next { st with B := insert e st.B, log := .absent e :: st.log })
    else .test e (next { st with B := insert e st.B, log := .absent e :: st.log })
                 (next { st with P := insert e st.P, log := .present e :: st.log })

/-- A block followed by its cut, with the cutoff check after the full block. -/
def endBlock (K : State m n → TTree m n (Label m n)) (st : State m n) :
    TTree m n (Label m n) :=
  let st' : State m n := { st with log := .cut st.P st.B :: st.log }
  .cut (if k ≤ st.P.card then .leaf (.cutoff, st') else K st')

/-- **The stage tree.**  `fuel` bounds the number of stages (`k + 1` suffice, §Tree). -/
def tree (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ℕ → State m n → TTree m n (Label m n)
  | 0, st => .cut (.leaf (if k ≤ st.P.card then .cutoff else .exhausted, st))
  | fuel+1, st0 =>
    starBlock Eset true (sat st0) st0 <| endBlock k fun st =>
    match candidate Eset U st family 0 with
    | none => .cut (.leaf (.failure, st))
    | some (i, J) =>
      commit ((covering Eset J).toList) { st with log := .stage i :: st.log } <|
        endBlock k fun st1 =>
      starBlock Eset false (query st1 J) st1 <| endBlock k fun st2 =>
      testBlock Eset k (J.C.toList) st2 <| endBlock k fun st3 =>
      if Decided Eset U st3 J then .cut (.leaf (.success i, st3))
      else tree family query sat fuel
        { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

def allSupports (P B : Finset (E m n)) : Finset (Finset (E m n)) :=
  ((B.filter fun b => ¬ Conflicts b P).powerset.image fun B' => P ∪ B').filter
    fun T => IsMatching T ∧ k ≤ T.card

abbrev CutList (m n : ℕ) := List (Finset (E m n) × Finset (E m n))

def commitS : List (E m n) → State m n → (State m n → CutList m n) → CutList m n
  | [], st, K => K st
  | e :: es, st, K =>
    if e ∈ st.P then commitS es st K
    else commitS es { st with P := insert e st.P, log := .commit e :: st.log } K

def starBlockS (isSat : Bool) : List (Vtx m n) → State m n → (State m n → CutList m n) →
    CutList m n
  | [], st, K => K st
  | w :: ws, st, K =>
    if FreeV st.P w then
      (edgesAt w).toList.flatMap fun e =>
        let s : Step m n := if isSat then Step.sat w e else Step.star w e
        let st' : State m n := { st with P := insert e st.P, log := s :: st.log }
        if At w e ∧ ¬ Conflicts e (st.P ∪ Eset) then
          if e ∈ st.B then [(st'.P, st.B)]   -- the discarded answer's cut (answer in P)
          else starBlockS isSat ws st' K
        else []
    else starBlockS isSat ws st K

def testBlockS : List (E m n) → State m n → (State m n → CutList m n) → CutList m n
  | [], st, K => K st
  | e :: es, st, K =>
    let next : State m n → CutList m n := fun st' =>
      let st'' : State m n := { st' with log := .cut st'.P st'.B :: st'.log }
      (st'.P, st'.B) :: (if k ≤ st'.P.card then [] else testBlockS es st'' K)
    if e ∈ st.P ∨ e ∈ st.B then testBlockS es st K
    else if e ∈ Eset then next { st with P := insert e st.P, log := .force e :: st.log }
    else if Conflicts e (st.P ∪ Eset) then
      next { st with B := insert e st.B, log := .absent e :: st.log }
    else next { st with B := insert e st.B, log := .absent e :: st.log } ++
         next { st with P := insert e st.P, log := .present e :: st.log }

def endBlockS (K : State m n → CutList m n) (st : State m n) : CutList m n :=
  let st' : State m n := { st with log := .cut st.P st.B :: st.log }
  (st.P, st.B) :: (if k ≤ st.P.card then [] else K st')

def treeS (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ℕ → State m n → CutList m n
  | 0, st => [(st.P, st.B)]
  | fuel+1, st0 =>
    starBlockS Eset true (sat st0) st0 <| endBlockS k fun st =>
    match candidate Eset U st family 0 with
    | none => [(st.P, st.B)]
    | some (i, J) =>
      commitS ((covering Eset J).toList) { st with log := .stage i :: st.log } <|
        endBlockS k fun st1 =>
      starBlockS Eset false (query st1 J) st1 <| endBlockS k fun st2 =>
      testBlockS Eset k (J.C.toList) st2 <| endBlockS k fun st3 =>
      if Decided Eset U st3 J then [(st3.P, st3.B)]
      else treeS family query sat fuel
        { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

/-- **The global support family**: `allSupports` at every cut node of `root`. -/
def globalFamily (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Finset (Finset (E m n)) :=
  ((treeS Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩).map
    fun q => allSupports k q.1 q.2).foldr (· ∪ ·) ∅

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Stage
open Matching
variable {n b : ℕ}
def smallIdx (n b k : ℕ) : Finset (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) :=
  (univ.filter fun E' : Finset (E (n+b) n) => IsMatching E' ∧ E'.card < k).sigma
    fun E' => E'.powerset

def supportFamily (n b ks kt D : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  ((smallIdx n b ks).biUnion fun i => globalFamily i.1 i.2 kt fam query sat).filter
    fun T => 2 * T.card ≤ D

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Stage
open Matching TheoremP.Light TheoremP.Light.Classes
def denseV {M B : ℕ} (J : Finset (E (M+B) M)) : Finset (Vtx (M+B) M) :=
  (heavy J univ univ ((M:ℝ)/100)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (heavyCol J univ univ ((M:ℝ)/100)).map ⟨Sum.inr, Sum.inr_injective⟩

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Leaves
open Matching Stage
variable {m n:ℕ}
def termOf (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) : Term m n :=
  ⟨Hs, fun w => edgesAt w \ Jset, Jset.filter fun e => ∀ w ∈ Hs, e ∉ edgesAt w⟩

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Matching
variable {a b m n:ℕ}
def Term.pull (r : Restriction a b m n) (J : Term a b) : Term m n :=
  ⟨r.heavy J.H, fun w => r.residual (J.A (r.vertex w)), r.residual J.C⟩

/-- `r` does not kill `J`. -/
def Alive (r : Restriction a b m n) (J : Term a b) : Prop :=
  (∀ w ∈ J.H, ∀ e ∈ r.fixed, At w e → e ∈ J.A w) ∧ Disjoint r.fixed J.C

def aliveFamily (r : Restriction a b m n) (Fb : List (Term a b)) : List (Term m n) :=
  (Fb.filter fun x => decide (Alive r x)).map (Term.pull r)

end TheoremP.Mobius.Stage

namespace TheoremP.Graded.Tail
open Matching
variable {m n:ℕ}
def weightSum (S : Finset (Finset (E m n))) : ℝ :=
  ∑ X ∈ S, (3/(n:ℝ))^X.card

end TheoremP.Graded.Tail

namespace FregeAppendixC
abbrev SizedSet (X : Type) (k : ℕ) := {A : Finset X // A.card=k}

abbrev Half (X : Type) (M : ℕ) := SizedSet X M

def contains {X : Type} {M : ℕ} (x : X) (A : Half X M) : Prop := x ∈ A.1

abbrev RandomTerm (R C : Type) (w M : ℕ) := SizedSet R w × (R→Half C M)

end FregeAppendixC

namespace TheoremP.Mobius.Stage
open Matching FregeAppendixC
variable {M n b w L:ℕ}
abbrev OriginalTerm (M b w : ℕ) := RandomTerm (Fin (2*M+b)) (Fin (2*M)) w M
abbrev FirstR (M b : ℕ) := Restriction (2*M+b) (2*M) (M+b) M
abbrev SecondR (M n b : ℕ) := Restriction (M+b) M (n+b) n

def appendixForbidden (T : OriginalTerm M b w) : Finset (E (2*M+b) (2*M)) :=
  univ.filter fun e=>e.1∈T.1.1 ∧ ¬ contains e.2 (T.2 e.1)

def appendixFirstTerm (ρ : FirstR M b) (T : OriginalTerm M b w) : Term (M+b) M :=
  Leaves.termOf (ρ.residual (appendixForbidden T)) (denseV (ρ.residual (appendixForbidden T)))

def appendixFamily (ρ : FirstR M b) (τ : SecondR M n b)
    (a:Fin L→OriginalTerm M b w) : List (Term (n+b) n) :=
  aliveFamily τ (((List.ofFn a).filter fun T=>decide (Disjoint ρ.fixed (appendixForbidden T))).map
    (appendixFirstTerm ρ))

open ModTree
def appendixTreeTerm (p:ℕ) (T:OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .neg (.dis ((appendixForbidden T).toList.map Tree.var))

def appendixTreeList (p:ℕ) (a:Fin L→OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .dis (List.ofFn fun i=>appendixTreeTerm p (a i))

theorem appendixCEmptyPolicies (a p : ℕ) :
    ∃ r₀:ℕ, ∀ r≥r₀, ∀ M n b D : ℕ,
      let t:=6*(r+1)
      let k:=2^20*t
      let w:=t/100
      n≤t^a → 2^269*t^2≤n → 1≤b → b≤n → n≤M →
      (M:ℝ)/n≤(1/2^42:ℝ)*t → 2*k≤D →
      ∃ L:ℕ,∃ families:Fin (2^(t/20))→Fin L→OriginalTerm M b w,
        ModTree.size (List.ofFn fun j=>appendixTreeList p (families j))≤2^r ∧
        ∀ (ρ:FirstR M b) (τ:SecondR M n b), ∃ j:Fin (2^(t/20)),
          ∀ fam:List (Term (n+b) n), fam.Perm (appendixFamily ρ τ (families j)) →
          ((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam (fun _ _=>[]) (fun _=>[])).filter fun S=>S.card=k).card:ℝ) ∧
          1≤TheoremP.Graded.Tail.weightSum (supportFamily n b (2*k) k D fam
            (fun _ _=>[]) (fun _=>[])):= by
  sorry

end TheoremP.Mobius.Stage


end
end FregeCanonicalPart3

section FregeCanonicalPart4

/-! Independent full paper statement surface, extending the original
eight statements with the separately proved deductions. -/

open Classical Finset
noncomputable section
namespace PublishedFrege
open ModFrege TheoremP
set_option autoImplicit false
set_option exponentiation.threshold 1024
abbrev codeCoeff (p d : ℕ) : ℕ := 2^89*(d+1)^2*p^2*(p-1)^(6*d-4)

abbrev ontoExampleB (p d N : ℕ) : ℕ :=
  p^⌊((d:ℝ)/((6*d-4:ℕ):ℝ))*Real.logb (p:ℝ) (N:ℝ)⌋₊

theorem codesLog {p d N : ℕ} [Fact p.Prime] (hd : 1≤d)
    {m : Fin (N+1) → ℕ} (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
    {F : CNF (TheoremP.Graded.CodeVar m)}
    (hF : F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c)
    (l : ModTree.Script p (TheoremP.Graded.CodeVar m)) (limit : ModTree.depth l≤d)
    (ref : ModTree.Refutes F l) :
    ((N:ℝ)/(codeCoeff p d:ℝ))^(((6*d-4:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  sorry

theorem codesUniform (p d : ℕ) [Fact p.Prime] (hd : 1≤d) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (m : Fin (N+1)→ℕ) (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
        (F : CNF (TheoremP.Graded.CodeVar m)),
        F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c →
        ∀ l : ModTree.Script p (TheoremP.Graded.CodeVar m), ModTree.Refutes F l →
          ModTree.depth l≤d →
          (2:ℝ)^(c₀*(N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹))<(ModTree.size l:ℝ) := by
  sorry

theorem surplusLogMin {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B)
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    min (((N:ℝ)/(2*(A p d:ℝ)))^(((6*d-9:ℕ):ℝ)⁻¹))
      (((N:ℝ)/(2*(U p d:ℝ)*((B-1:ℕ):ℝ)))^(((5*d-8:ℕ):ℝ)⁻¹))/6-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

theorem surplusPersistent {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B) (hN:1≤N)
    (K:ℝ) (hK:0<K) (hSurplus:((B-1:ℕ):ℝ)≤(K*(N:ℝ)^(((d-1:ℕ):ℝ)/((6*d-9:ℕ):ℝ))))
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    (min ((2*(A p d:ℝ))^(((6*d-9:ℕ):ℝ)⁻¹))⁻¹
        ((2*(U p d:ℝ)*K)^(((5*d-8:ℕ):ℝ)⁻¹))⁻¹) *
      (N:ℝ)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  sorry

theorem surplusSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:2≤d)
    (B:ℕ→ℕ) (hBp:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-8)/(N:ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)),
      F⊆FPHPT (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  sorry

theorem varyingPrimeLog {p d N:ℕ} [Fact p.Prime] (hd:2≤d) (hN:1≤N)
    (θ:ℝ) (hpN:(p:ℝ)≤(N:ℝ)^θ)
    {F:CNF (Var N)} (hF:F⊆FPHP N) {l:ModTree.Script p (Var N)}
    (ref:ModTree.Refutes F l) (limit:ModTree.depth l≤d) :
    (N:ℝ)^((1-((6*d-2:ℕ):ℝ)*θ)/((6*d-9:ℕ):ℝ))/
      (2^492*((d:ℝ)+1)^2)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

theorem ontoSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:1≤d)
    (B:ℕ→ℕ) (hBpos:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-4)/(N:ℝ))
      Filter.atTop (nhds 0))
    (hV:Filter.Tendsto (fun N:ℕ=>Real.log (N:ℝ)^d/((p^(padicValNat p (B N)):ℕ):ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)), F⊆ontoFPHP (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  sorry

theorem ontoPowerExample {p d N:ℕ} [Fact p.Prime] (hd:1≤d) (hN:1≤N)
    {F:CNF (Fin (N+ontoExampleB p d N)×Fin N)}
    (hF:F⊆ontoFPHP (Fin (N+ontoExampleB p d N)) (Fin N))
    (l:ModTree.Script p (Fin (N+ontoExampleB p d N)×Fin N)) (limit:ModTree.depth l≤d)
    (ref:ModTree.Refutes F l) :
    min ((2^59*((d:ℝ)+1)*p)^(((5*d-4:ℕ):ℝ)⁻¹))⁻¹
        ((2^30*((d:ℝ)+1)*p)^((d:ℝ)⁻¹))⁻¹ *
      (N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹)/(6*((p:ℝ)-1))-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

end PublishedFrege

namespace FregePaperArithmetic
theorem linearSurplusRootBound (N U B ell : ℝ) (f : ℕ)
    (hN:0<N) (hU:0<U) (hB:0<B) (hell:0<ell) (hf:0<f)
    (hlin:ell*N≤B) :
    (N/(2*U*B))^((f:ℝ)⁻¹) ≤ ((2*U*ell)⁻¹)^((f:ℝ)⁻¹) := by
  sorry

end FregePaperArithmetic


end
end FregeCanonicalPart4
