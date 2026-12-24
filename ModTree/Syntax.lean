module
public import ModFrege.Syntax

@[expose] public section
/-! Independently formalized ordered-tree written calculus and canonical names.
Mathematical interface: Xiao arXiv:2612.22450v1 §2; Kielhorn
doi:10.5281/zenodo.25571704 §2. This file derives from our separate
public-statement transcription FregeChallenge, not upstream implementation. -/
noncomputable section
open Classical Finset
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
