module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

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
