module

public import TheoremP.D9OrdinaryScan

@[expose] public section

/-!
# Decoding dense corrections without an oracle for the marked set

Scan the fixed list in its original order. A wrong first pass exposes a
fresh edge in the allowed dense correction set. Its full-board endpoint
is named by an index in the current term. On the matching side of the
output there is a unique edge at that endpoint. After a finite list of
such digits the scan returns the same entry as the fully corrected scan.
The final equation charges one previously unmarked edge per digit.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred

variable {M N Q : ℕ} (v : View M N)

private theorem first_or_bad {A B : Finset (E M N)} (hsub : A ⊆ B) :
    ∀ (xs : List (Term M N)) (a q : ℕ) (Y : Term M N),
      firstPassB (v.accept B) xs a = some (q,Y) →
      firstPassB (v.accept A) xs a = some (q,Y) ∨
      ∃ j X, firstPassB (v.accept A) xs a = some (j,X) ∧ X ∈ xs ∧
        v.accept A X ∧ ¬v.accept B X := by
  intro xs
  induction xs with
  | nil => intro a q Y h; simp [firstPassB] at h
  | cons X xs ih =>
    intro a q Y h
    by_cases hB : v.accept B X
    · left
      rw [firstPassB,ite_eq_left (v.accept_mono hsub hB)]
      rwa [firstPassB,ite_eq_left hB] at h
    rw [firstPassB,ite_eq_right hB] at h
    rw [firstPassB]
    split <;> rename_i hA
    · exact .inr ⟨a,X,rfl,List.mem_cons_self,hA,hB⟩
    rcases ih (a+1) q Y h with he | ⟨j,Z,hz,hZ,ha,hb⟩
    · exact .inl he
    · exact .inr ⟨j,Z,hz,List.mem_cons_of_mem _ hZ,ha,hb⟩

private lemma fresh_edge {A B : Finset (E M N)} {X : Term M N}
    (ha : v.accept A X) (hb : ¬v.accept B X) :
    ∃ w ∈ X.H, ∃ e ∈ B, e ∉ A ∧ At w e := by
  by_contra! h
  apply hb
  refine ⟨fun w hw => ?_,ha.2⟩
  obtain ⟨e,he,hat,hallow⟩ := ha.1 w hw
  obtain ⟨hR,hA⟩ := mem_sdiff.mp he
  exact ⟨e,mem_sdiff.mpr ⟨hR,fun hB => h w hw e hB hA hat⟩,hat,hallow⟩

variable (xs : List (Term M N))

def View.correct (v : View M N) (xs : List (Term M N)) (A : Finset (E M N))
    (d : Fin Q) : Option (E M N) := do
  let (_,X) ← v.scan A xs
  let w ← commitField.read v.image X d
  edgeAt v.image w

def View.consume (v : View M N) (xs : List (Term M N)) :
    List (Fin Q) → Finset (E M N) → Option (Finset (E M N))
  | [], A => some A
  | d :: ds, A => (v.correct xs A d).bind fun e => v.consume xs ds (insert e A)

theorem correction_path [NeZero Q] (himage : IsMatching v.image)
    (hQ : ∀ X ∈ xs, X.H.card ≤ Q)
    {B : Finset (E M N)} (hb : B ⊆ v.image) {q : ℕ} {Y : Term M N}
    (hwin : v.scan B xs = some (q,Y)) (A : Finset (E M N)) (ha : A ⊆ B) :
    ∃ (ds : List (Fin Q)) (C : Finset (E M N)), v.consume xs ds A = some C ∧
      A ⊆ C ∧ C ⊆ B ∧ C.card = A.card + ds.length ∧ v.scan C xs = some (q,Y) := by
  rcases first_or_bad v ha (xs.map Term.clean) 0 q Y hwin with h | ⟨j,X,hj,hX,h₁,h₂⟩
  · exact ⟨[],A,rfl,Subset.rfl,ha,rfl,h⟩
  obtain ⟨w,hw,e,he,hne,hat⟩ := fresh_edge v h₁ h₂
  have hsize : X.H.card ≤ Q := by
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hX
    exact hQ Z hZ
  obtain ⟨d,hd,hr⟩ := commit_read himage X hw (hb he) hat hsize
  have hs : v.scan A xs = some (j,X) := hj
  have heq : v.correct xs A d = some e := by simp [View.correct,hs,hd,hr]
  have hne' := card_lt_card (show A ⊂ B from ⟨ha,fun h => hne (h he)⟩)
  obtain ⟨ds,C,hc,hac,hcb,hcard,hres⟩ :=
    correction_path himage hQ hb hwin (insert e A) (insert_subset he ha)
  refine ⟨d::ds,C,?_,Subset.trans (subset_insert _ _) hac,hcb,?_,hres⟩
  · rw [View.consume,heq,Option.bind_some]
    exact hc
  · rw [hcard,card_insert_of_notMem hne,List.length_cons]
    omega
termination_by B.card - A.card
decreasing_by rw [card_insert_of_notMem hne]; omega

end TheoremP.Mobius.Stage.Ordinary
