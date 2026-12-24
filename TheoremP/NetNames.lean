module

public import TheoremP.CommonLight

@[expose] public section
/-! Original gate names and signs. No normal form assumption on the net. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded
variable {p d : ℕ} {σ ι : Type} (G : Net p σ ι d)

def flip (b : Bool) (z : Poly p σ) := if b then 1-z else z

def NegLaws (B : ι → Poly p σ) :=
  ∀ {i j}, G.atGate i = .neg j → B i = 1 - B j

structure EndAt (i : ι) (u : ι × Bool) : Prop where
  stop : ∀ j, G.atGate u.1 ≠ .neg j
  lower : G.depth u.1 ≤ G.depth i
  value : ∀ B, NegLaws G B → B i = flip u.2 (B u.1)

/-- Skip any number of negations. Their depth need only be nonincreasing. -/
theorem endpoint (i : ι) : ∃ u, EndAt G i u := by
  induction i using (measure G.rank).wf.induction with
  | h i ih =>
    by_cases he : ∃ j, G.atGate i = .neg j
    · obtain ⟨j,hj⟩ := he
      have h : (G.atGate i).child j := by rw [hj]; exact rfl
      obtain ⟨⟨l,b⟩,hl⟩ := ih j (G.before h)
      refine ⟨(l,!b),hl.stop,hl.lower.trans (G.lowerNeg hj),?_⟩
      intro B hB
      rw [hB hj,hl.value B hB]
      cases b <;> simp [flip]
    · exact ⟨(i,false),fun j e => he ⟨j,e⟩,le_rfl,fun _ _ => rfl⟩

def stem (i : ι) := (endpoint G i).choose
def base (i : ι) := (stem G i).1
def sign (i : ι) := (stem G i).2
lemma stem_spec (i : ι) : EndAt G i (base G i,sign G i) := (endpoint G i).choose_spec

def children (i : ι) : Finset ι := match G.atGate i with
  | .dis s => s
  | _ => ∅

lemma children_dis {i : ι} {s : Finset ι} (h : G.atGate i = .dis s) :
    children G i = s := by simp [children,h]

def IsOr (i : ι) := 0 < G.depth i ∧ ∃ s, G.atGate i = .dis s
def IsOdd (i : ι) := sign G i = true ∧ IsOr G (base G i)
def odd (i : ι) := (children G i).filter (IsOdd G)
def rest (i : ι) := (children G i).filter (fun j => ¬IsOdd G j)
def expand (i : ι) := if IsOr G (base G i) then children G (base G i) else {i}
def flat (i : ι) := (rest G i).biUnion (expand G)

lemma partition [LinearOrder ι] {i : ι} {s : Finset ι} (h : G.atGate i = .dis s) :
    odd G i ∪ rest G i = s := by
  rw [odd,rest,filter_union_filter_not_eq,children_dis G h]

variable [Fact p.Prime]

/-- Arbitrary choices at disjunction names. All other gates use their exact polynomials. -/
structure Values (D B : ι → Poly p σ) : Prop where
  input : ∀ {i y}, G.atGate i = .input y → B i = X y
  extra : ∀ {i j}, G.atGate i = .extra j → B i = 0
  neg : NegLaws G B
  md : ∀ {i a s}, G.atGate i = .md a s → B i = modPoly a s B
  dis : ∀ {i s}, G.atGate i = .dis s → B i = D i

def calcAt (D : ι → Poly p σ) (i : ι) (B : ι → Poly p σ) : Poly p σ :=
  match G.atGate i with
  | .input y => X y
  | .extra _ => 0
  | .neg j => 1-B j
  | .md a s => modPoly a s B
  | .dis _ => D i

lemma calc_eq (D : ι → Poly p σ) (i : ι) {B B' : ι → Poly p σ}
    (he : ∀ j, (G.atGate i).child j → B j = B' j) :
    calcAt G D i B = calcAt G D i B' := by
  unfold calcAt
  cases e : G.atGate i <;> rw [e] at he
  · exact congrArg (1 - ·) (he _ rfl)
  · simp only [modPoly,Multiset.map_congr rfl he]

theorem values (D : ι → Poly p σ) : ∃ B, Values G D B := by
  let f (i : ι) (a : ∀ j, (measure G.rank).rel j i → Poly p σ) :=
    calcAt G D i (fun j => if h : G.rank j < G.rank i then a j h else 0)
  let B := (measure G.rank).wf.fix (C:=fun _ => Poly p σ) f
  have eq (i : ι) : B i = calcAt G D i B := by
    unfold B
    rw [WellFounded.fix_eq]
    apply calc_eq
    intro j hj
    exact dite_eq_left (G.before hj)
  refine ⟨B,?_,?_,?_,?_,?_⟩
  · intro i y h; simpa only [calcAt,h] using eq i
  · intro i j h; simpa only [calcAt,h] using eq i
  · intro i j h; simpa only [calcAt,h] using eq i
  · intro i a s h; simpa only [calcAt,h] using eq i
  · intro i s h; simpa only [calcAt,h] using eq i

lemma values_agree {D D' B B' : ι → Poly p σ} (v : Values G D B) (v' : Values G D' B')
    (hh : ∀ i, G.depth i ≤ 1 → D i = D' i) (i : ι) (hi : G.depth i ≤ 1) :
    B i = B' i := by
  induction i using (measure G.rank).wf.induction with
  | h i ih =>
    cases h : G.atGate i with
    | input _ => rw [v.input h,v'.input h]
    | extra _ => rw [v.extra h,v'.extra h]
    | dis _ => rw [v.dis h,v'.dis h,hh i hi]
    | neg j =>
      rw [v.neg h,v'.neg h,ih j (G.before (by rw [h]; exact rfl)) ((G.lowerNeg h).trans hi)]
    | md a s =>
      have e : s.map B = s.map B' := Multiset.map_congr rfl fun j hj =>
        ih j (G.before (by rw [h]; exact hj)) ((G.lowerMod h j hj).le.trans hi)
      rw [v.md h,v'.md h,modPoly,modPoly,e]

end TheoremP.Mobius.NetData
