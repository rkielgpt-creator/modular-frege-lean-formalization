module

public import TheoremP.D9JointWord
public import TheoremP.D9ClassFlags

@[expose] public section

/-!
# A class step of the two-history argument

Once the two histories have synchronized a stage, its offset, source,
class length, choice of threshold and pending marks suffice. The two
boards may differ. Equality of the visible fields gives equality of the
center sets, all corresponding support edges and both membership tests.
-/

noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Orig" => Vtx (m+b) m
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Board" => Finset (E (m+b) m)

theorem equal_flags {T T' E₁ E₂ U₁ U₂ : Board} {C C' : Finset Orig} {a b' : ℕ}
    (hm : IsMatching T) (hm' : IsMatching T') (hc : C.card = a) (hc' : C'.card = b')
    (hs : C = C') (ha : classAnswers T C = classAnswers T' C')
    (h : List.ofFn (classFlags (a := a) E₁ U₁ T C) =
         List.ofFn (classFlags (a := b') E₂ U₂ T' C')) :
    classAnswers T C ∩ E₁ = classAnswers T' C' ∩ E₂ ∧
    classAnswers T C ∩ U₁ = classAnswers T' C' ∩ U₂ := by
  subst C'
  subst a
  subst b'
  have hf : classFlags (a := C.card) E₁ U₁ T C = classFlags E₂ U₂ T' C :=
    List.ofFn_injective h
  obtain ⟨hE,hU⟩ := classFlags_both hm (rfl : C.card = C.card) E₁ U₁
  obtain ⟨hE',hU'⟩ := classFlags_both hm' (rfl : C.card = C.card) E₂ U₂
  rw [← hE,← hU,← hE',← hU',ha,hf]
  exact ⟨rfl,rfl⟩

variable [NeZero N₂]

structure BlockReads (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t)
    (R T E₀ U : Board) (d : Feed m b t) (fs : List Frm) (r : Fin j → ChronoField)
    (u : Fin j → ℕ) : Prop extends Reads ht hj w d fs r u where
  matching : IsMatching T
  bits : ∀ i, d.bits i = (flagsTape E₀ U T fs)[i]?.getD 0
  edges : ∀ (pre : List Frm) (f : Frm) (post : List Frm), fs = pre ++ f::post →
    readFrameEdges w R (collect pre).length f.cs.length f.cs.toFinset =
      classAnswers T f.cs.toFinset

theorem BlockReads.agree {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {d d' : Feed m b t} {pre pre' fs gs : List Frm} {f g : Frm} {r r' : Fin j → ChronoField}
    {R T T' E₁ E₂ U₁ U₂ : Board} {u v : Fin j → ℕ}
    (h : BlockReads ht hj w R T E₁ U₁ d (pre ++ f::fs) r u)
    (h' : BlockReads ht hj w R T' E₂ U₂ d' (pre' ++ g::gs) r' v)
    (ho : (collect pre).length = (collect pre').length)
    (ha : f.cs.length = g.cs.length) (hz : f.z = g.z) (hs : f.src = g.src)
    (pending : Finset Orig)
    (hp : pending ⊆ (collect (f::fs)).toFinset)
    (he : pending ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset)
    (hp' : pending ⊆ (collect (g::gs)).toFinset)
    (he' : pending ∩ g.cs.toFinset = d'.marked ∩ g.cs.toFinset) :
    f.cs.toFinset = g.cs.toFinset ∧
      classAnswers T f.cs.toFinset = classAnswers T' g.cs.toFinset ∧
      classAnswers T f.cs.toFinset ∩ E₁ = classAnswers T' g.cs.toFinset ∩ E₂ ∧
      classAnswers T f.cs.toFinset ∩ U₁ = classAnswers T' g.cs.toFinset ∩ U₂ := by
  obtain ⟨hc,hb⟩ := h.recovered.agree_frame h'.recovered ho ha hz hs pending hp he hp' he'
  have hA : classAnswers T f.cs.toFinset = classAnswers T' g.cs.toFinset := by
    rw [← h.edges pre f fs rfl, ← h'.edges pre' g gs rfl, ho, ha, hc]
  refine ⟨hc,hA,equal_flags h.matching h'.matching (List.toFinset_card_of_nodup f.nd)
    (List.toFinset_card_of_nodup g.nd) hc hA ?_⟩
  rw [← flagsTape_block E₁ U₁ T pre fs f, ← flagsTape_block E₂ U₂ T' pre' gs g]
  simp only [h.bits,h'.bits] at hb
  exact hb

end TheoremP.Mobius.Stage.ClassFrame
