module

public import TheoremP.NetFunctional

@[expose] public section
/-! Padding a functional PHP net by adding unused pigeon labels.
Only the input labels move. All indices, rank and depth are unchanged. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege
variable {p d : ℕ} {P Q U ι : Type} (f : P ↪ U)

def liftPair (z : P × Q) := (f z.1,z.2)
def liftLiteral (z : Lit (P × Q)) : Lit (U × Q) := (liftPair f z.1,z.2)

def liftGate : Gate p (P × Q) ι → Gate p (U × Q) ι
  | .input z => .input (liftPair f z)
  | .extra j => .extra j
  | .neg i => .neg i
  | .dis s => .dis s
  | .md a s => .md a s

variable {g : Gate p (P × Q) ι}

lemma lift_child (i : ι) : (liftGate f g).child i ↔ g.child i := by cases g <;> rfl
lemma lift_neg (j : ι) : liftGate f g = .neg j ↔ g = .neg j := by
  cases g <;> simp [liftGate]
lemma lift_dis (s : Finset ι) : liftGate f g = .dis s ↔ g = .dis s := by
  cases g <;> simp [liftGate]
lemma lift_md (a : ZMod p) (s : Multiset ι) : liftGate f g = .md a s ↔ g = .md a s := by
  cases g <;> simp [liftGate]
lemma lift_input (z : P × Q) :
    liftGate f g = .input (liftPair f z) ↔ g = .input z := by
  have hinj : Function.Injective (liftPair (Q:=Q) f) :=
    fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg (@Prod.snd U Q) h)
  cases g <;> simp [liftGate,hinj.eq_iff]

variable (G : Net p (P × Q) ι d)
def padNet : Net p (U × Q) ι d where
  atGate i := liftGate f (G.atGate i)
  rank := G.rank
  depth := G.depth
  before h := G.before ((lift_child f _).mp h)
  limit := G.limit
  lowerNeg h := G.lowerNeg ((lift_neg f _).mp h)
  lowerOr h := G.lowerOr ((lift_dis f _).mp h)
  lowerMod h := G.lowerMod ((lift_md f _ _).mp h)

lemma pad_dis {i : ι} {s : Finset ι} (h : G.dis i s) : (padNet f G).dis i s := by
  simpa only [Net.dis,padNet,lift_dis] using h

lemma pad_neg {i j : ι} (h : G.atGate i = .neg j) : (padNet f G).atGate i = .neg j :=
  (lift_neg f _).mpr h

lemma pad_md {i : ι} {a : ZMod p} {s : Multiset ι} (h : G.atGate i = .md a s) :
    (padNet f G).atGate i = .md a s := (lift_md f _ _).mpr h

lemma pad_match {i : ι} {z : Lit (P × Q)} (h : G.matchLit i z) :
    (padNet f G).matchLit i (liftLiteral f z) := by
  simpa only [Net.matchLit,liftLiteral,padNet,lift_neg,lift_input] using h

lemma pad_short {B M Y R : ι} (h : G.Short B M Y R) : (padNet f G).Short B M Y R := by
  have branch {a} (hb : G.Branch B M Y a) : (padNet f G).Branch B M Y a := by
    simpa only [Net.Branch,padNet,lift_md] using hb
  cases h with
  | a hb hn hd => exact .a (branch hb) (pad_neg f G hn) (pad_dis f G hd)
  | b hb hn hd => exact .b (branch hb) (pad_neg f G hn) (pad_dis f G hd)
  | c hb hn hy hd => exact .c (branch hb) (pad_neg f G hn) (pad_neg f G hy) (pad_dis f G hd)
  | d hb hn hm hd => exact .d (branch hb) (pad_neg f G hn) (pad_neg f G hm) (pad_dis f G hd)

variable [Fintype Q]
lemma pad_clause {C : Finset (Lit (P × Q))} (h : C ∈ FPHPT P Q) :
    C.image (liftLiteral f) ∈ FPHPT U Q := by
  rcases h with (⟨i,rfl⟩|⟨i,j,a,hij,rfl⟩)|⟨i,a,b,hab,rfl⟩
  · exact Or.inl (Or.inl ⟨f i,by ext; simp [posClause,image_image,Function.comp_def,liftLiteral,liftPair]⟩)
  · exact Or.inl (Or.inr ⟨f i,f j,a,f.injective.ne hij,by simp [negPairT,liftLiteral,liftPair]⟩)
  · exact Or.inr ⟨f i,a,b,hab,by simp [negPairT,liftLiteral,liftPair]⟩

variable {F : CNF (P × Q)}

lemma pad_proved (hF : F ⊆ FPHPT P Q) {i : ι} (proof : Proved G F i) :
    Proved (padNet f G) (FPHPT U Q) i := by
  induction proof with
  | input hc hd hl =>
    apply Proved.input (pad_clause f (hF hc)) (pad_dis f G hd)
    intro l h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,he⟩ := hl z hz
    exact ⟨j,hj,pad_match f G he⟩
  | weaken _ hd hi ih => exact .weaken ih (pad_dis f G hd) hi
  | enlarge _ hs ht h ih => exact .enlarge ih (pad_dis f G hs) (pad_dis f G ht) h
  | cut _ _ hn hi hj hk p1 p2 =>
    exact .cut p1 p2 (pad_neg f G hn) (pad_dis f G hi) (pad_dis f G hj) (pad_dis f G hk)
  | merge _ ha hi hj ih => exact .merge ih (pad_dis f G ha) (pad_dis f G hi) (pad_dis f G hj)
  | nest _ ha hi hj ih => exact .nest ih (pad_dis f G ha) (pad_dis f G hi) (pad_dis f G hj)
  | em hn hd => exact .em (pad_neg f G hn) (pad_dis f G hd)
  | m1 h => exact .m1 (pad_md f G h)
  | m2 ha hm hn => exact .m2 ha (pad_md f G hm) (pad_neg f G hn)
  | m3 hs h =>
    apply Proved.m3
    · simpa only [Net.Shift,padNet,lift_md] using hs
    · simpa only [Net.Full,Net.AndGate,Net.IffGate,Net.dis,padNet,lift_neg,lift_dis] using h
  | short h => exact .short (pad_short f G h)

theorem pad_refutation (hF : F ⊆ FPHPT P Q) (h : Refutation G F) :
    Refutation (padNet f G) (FPHPT U Q) := by
  obtain ⟨i,he,hp⟩ := h
  exact ⟨i,pad_dis f G he,pad_proved f G hF hp⟩

end TheoremP.Mobius.NetData
