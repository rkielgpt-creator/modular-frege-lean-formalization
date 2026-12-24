module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section
/-! Independently formalized syntax for ordered Boolean/modular proof networks.
Mathematical interface: Xiao, arXiv:2612.22450v1, §2; Ryan Kielhorn,
doi:10.5281/zenodo.25571704, §2. No upstream proof implementations used. -/
noncomputable section
open Classical Finset
namespace ModFrege
abbrev Lit (σ : Type) := σ × Bool
abbrev CNF (σ : Type) := Set (Finset (Lit σ))

inductive Gate (p : ℕ) (σ ι : Type)
  | input (x : σ)
  | extra (id : ℕ)
  | neg (j : ι)
  | dis (s : Finset ι)
  | md (a : ZMod p) (s : Multiset ι)

variable {p ℓ : ℕ} {σ ι : Type}

def Gate.child (i : ι) : Gate p σ ι → Prop
  | .input _ | .extra _ => False
  | .neg j => i = j
  | .dis s => i ∈ s
  | .md _ s => i ∈ s

structure Net (p : ℕ) (σ ι : Type) (ℓ : ℕ) where
  atGate : ι → Gate p σ ι
  rank : ι → ℕ
  depth : ι → ℕ
  before : ∀ {i j}, Gate.child j (atGate i) → rank j < rank i
  limit : ∀ i, depth i ≤ ℓ
  lowerNeg : ∀ {i j}, atGate i = .neg j → depth j ≤ depth i
  lowerOr : ∀ {i s}, atGate i = .dis s → ∀ j ∈ s, depth j < depth i
  lowerMod : ∀ {i a s}, atGate i = .md a s → ∀ j ∈ s, depth j < depth i

namespace Net
variable (G : Net p σ ι ℓ)

def dis (i : ι) (s : Finset ι) : Prop := G.atGate i = .dis s ∨ s = {i}

def matchLit (i : ι) (l : Lit σ) : Prop :=
  if l.2 = true then G.atGate i = .input l.1 else
    ∃ j, G.atGate i = .neg j ∧ G.atGate j = .input l.1

def Branch (B M Y : ι) (k : ZMod p) : Prop :=
  ∃ r l, G.atGate M = .md (r-k) l ∧ G.atGate Y = .md r (B ::ₘ l)

def Shift (B X Y Z : ι) : Prop :=
  ∃ r l, G.atGate X = .md r l ∧ G.atGate Y = .md r (B ::ₘ l) ∧
    G.atGate Z = .md (r-1) l

def AndGate (a b c : ι) : Prop :=
  ∃ x y z, G.atGate x = .neg a ∧ G.atGate y = .neg b ∧
    G.dis z {x,y} ∧ G.atGate c = .neg z

def IffGate (a b c : ι) : Prop :=
  ∃ x y u v, G.atGate x = .neg a ∧ G.atGate y = .neg b ∧
    G.dis u {x,b} ∧ G.dis v {a,y} ∧ G.AndGate u v c

def Full (B X Y Z R : ι) : Prop :=
  ∃ nb left right rhs, G.atGate nb = .neg B ∧ G.AndGate X nb left ∧
    G.AndGate Z B right ∧ G.dis rhs {left,right} ∧ G.IffGate Y rhs R

inductive Short : ι → ι → ι → ι → Prop
  | a {B M Y ny i} : G.Branch B M Y 0 → G.atGate ny = .neg Y → G.dis i {B,M,ny} →
      Short B M Y i
  | b {B M Y nm i} : G.Branch B M Y 0 → G.atGate nm = .neg M → G.dis i {B,nm,Y} →
      Short B M Y i
  | c {B M Y nb ny i} : G.Branch B M Y 1 → G.atGate nb = .neg B →
      G.atGate ny = .neg Y → G.dis i {nb,ny,M} → Short B M Y i
  | d {B M Y nb nm i} : G.Branch B M Y 1 → G.atGate nb = .neg B →
      G.atGate nm = .neg M → G.dis i {nb,Y,nm} → Short B M Y i
end Net

inductive Proved (G : Net p σ ι ℓ) (F : CNF σ) : ι → Prop
  | input {C s i} : C ∈ F → G.dis i s →
      (∀ l ∈ C, ∃ j ∈ s, G.matchLit j l) → Proved G F i
  | weaken {s i j} : Proved G F i → G.dis j s → i ∈ s → Proved G F j
  | enlarge {s t i j} : Proved G F i → G.dis i s → G.dis j t → s ⊆ t → Proved G F j
  | cut {i j k a b s t} : Proved G F i → Proved G F j → G.atGate b = .neg a →
      G.dis i (insert a s) → G.dis j (insert b t) → G.dis k (s ∪ t) → Proved G F k
  | merge {i j a s t} : Proved G F i → G.dis a s → G.dis i (insert a t) →
      G.dis j (s ∪ t) → Proved G F j
  | nest {i j a s t} : Proved G F j → G.dis a s → G.dis i (insert a t) →
      G.dis j (s ∪ t) → Proved G F i
  | em {a b i} : G.atGate b = .neg a → G.dis i {a,b} → Proved G F i
  | m1 {i} : G.atGate i = .md 0 0 → Proved G F i
  | m2 {i j a} : a ≠ 0 → G.atGate j = .md a 0 → G.atGate i = .neg j → Proved G F i
  | m3 {B X Y Z R} : G.Shift B X Y Z → G.Full B X Y Z R → Proved G F R
  | short {B M Y R} : G.Short B M Y R → Proved G F R

def Refutation (G : Net p σ ι ℓ) (F : CNF σ) : Prop :=
  ∃ i, G.dis i ∅ ∧ Proved G F i
end ModFrege

