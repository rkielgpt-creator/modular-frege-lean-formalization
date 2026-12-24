module

public import TheoremP.D9Orient

@[expose] public section

/-!
# Chronological correction batches with orientations

Retain every ordinary stage, even one that consumes no digits. A run
pays for a digit only on first insertion. From each batch and its view
the decoder gets the next mark set, the original source term and the
newly disclosed centers. The states and sources are theorem outputs,
not additional encoded fields.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode

variable {M N Q : ℕ} {α : Type}

def itinerary : List (Step M N) → List (ℕ × List (Step M N))
  | [] => []
  | .stage j :: l => itinerary l ++ [(j,l)]
  | _ :: l => itinerary l

theorem itinerary_mem (l : List (Step M N)) (p : ℕ × List (Step M N)) (hp : p ∈ itinerary l) :
    ∃ pre, l = pre ++ .stage p.1 :: p.2 := by
  induction l with
  | nil => simp [itinerary] at hp
  | cons s l ih =>
    by_cases hx : p ∈ itinerary l
    · obtain ⟨pre,h⟩ := ih hx
      exact ⟨s :: pre,by rw [List.cons_append,h]⟩
    · cases s <;> simp [itinerary,hx] at hp
      subst p
      exact ⟨[],rfl⟩

def View.readBatch (v : View M N) (xs : List (Term M N))
    (A : Finset (E M N)) (b : List (Fin Q × Bool)) :
    Option (Finset (E M N) × Term M N × Finset (Vtx M N)) := do
  let (C,X) ← v.replay xs A (b.map Prod.fst)
  let P ← v.notices xs b A
  pure (C,X,P)

variable (xs : List (Term M N)) (view : α → View M N)
    (src : α → Option (Term M N)) (live : α → Finset (E M N))
    (center : E M N → Vtx M N) (B : Finset (E M N))

inductive Run : List α → Finset (E M N) → List (List (Fin Q × Bool)) →
    Finset (E M N) → Prop
  | nil {A} (ha : A ⊆ B) : Run [] A [] A
  | cons {p ps A C R ds bs X}
      (hr : (view p).readBatch xs A ds = some (C,X,(C \ A).image center))
      (hs : src p = some X) (hsub : A ⊆ C) (hwin : C \ A ⊆ live p)
      (hc : C.card = A.card + ds.length)
      (tail : Run ps C bs R) : Run (p::ps) A (ds::bs) R

variable {xs view src live center B} {ps : List α} {A R : Finset (E M N)}
    {bs : List (List (Fin Q × Bool))}

theorem Run.cost (h : Run xs view src live center B ps A bs R) :
    R ⊆ B ∧ A ⊆ R ∧ bs.length = ps.length ∧ R.card = A.card + bs.flatten.length := by
  induction h with
  | nil ha => exact ⟨ha,Subset.rfl,rfl,by simp⟩
  | cons _ _ hab _ hc _ ih =>
    refine ⟨ih.1,Subset.trans hab ih.2.1,by simp [ih.2.2.1],?_⟩
    rw [ih.2.2.2,hc,List.flatten_cons,List.length_append,add_assoc]

/-- Induction works on arbitrary subplans. The budget and orientation
are fixed throughout, including at stages with an empty batch. -/
theorem build_run (xs : List (Term M N)) (view : α → View M N)
    (src : α → Option (Term M N)) (live : α → Finset (E M N))
    (center : E M N → Vtx M N) (B : Finset (E M N)) (ps : List α)
    (hc : ∀ e ∈ B, At (center e) e)
    (step : ∀ p ∈ ps, ∀ A ⊆ B, ∃ (ds : List (Fin Q)), ∃ C X,
      (view p).replay xs A ds = some (C,X) ∧ A ⊆ C ∧ C ⊆ B ∧
      C.card = A.card + ds.length ∧ C \ A ⊆ live p ∧ src p = some X)
    (A : Finset (E M N)) (ha : A ⊆ B) :
    ∃ (bs : List (List (Fin Q × Bool))), ∃ R, Run xs view src live center B ps A bs R := by
  induction ps generalizing A with
  | nil => exact ⟨[],A,.nil ha⟩
  | cons p ps ih =>
    obtain ⟨ds,C,X,hr,hac,hcb,hlen,hwin,hsrc⟩ := step p List.mem_cons_self A ha
    obtain ⟨d,hd,hnot⟩ := oriented_replay _ _ hr center (fun e he => hc e (hcb he))
    obtain ⟨bs,R,ht⟩ := ih (fun q hq => step q (List.mem_cons_of_mem _ hq)) C hcb
    refine ⟨d::bs,R,.cons ?_ hsrc hac hwin ?_ ht⟩
    · simp [View.readBatch,hd,hr,hnot]
    · rw [hlen,← hd,List.length_map]

end TheoremP.Mobius.Stage.Ordinary
