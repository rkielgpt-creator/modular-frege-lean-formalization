module

public import TheoremP.D9MaskFixed
public import TheoremP.D9WitnessPeel
public import TheoremP.D9Fb

@[expose] public section

/-!
# The ordinary-stage test in terms of visible data

The scan uses the full original list, with the unused entries of A removed.
Its matching is peeled using earlier commitments and centers. Its only
other inputs are the earlier answers, the two subclasses of earlier seed
answers, and the edges removed by dense marks. It never uses the hidden
restriction, including to decide which terms are alive.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred

variable {M N m n : ℕ}

/-- Inputs visible at an ordinary-stage scan. The center set, not its
ordering, matters to the peeling step. -/
structure View (M N : ℕ) where
  image : Finset (E M N)
  commits : Finset (E M N)
  centers : Finset (Vtx M N)
  answers : Finset (E M N)
  active : Finset (E M N)
  zero : Finset (E M N)

def View.remaining (v : View M N) := peel v.image v.commits v.centers.toList

def View.accept (v : View M N) (marked : Finset (E M N)) (J : Term M N) : Prop :=
  DenseOK J.H J.A ((v.remaining ∪ v.active) \ marked) ∧
  (∀ e ∈ v.zero, ∀ w ∈ J.H, At w e → e ∉ J.A w) ∧
  Disjoint J.C (v.remaining ∪ v.answers)

def View.scan (v : View M N) (marked : Finset (E M N)) (xs : List (Term M N)) :=
  firstPassB (v.accept marked) (xs.map Term.clean) 0

lemma View.accept_clean (v : View M N) (marked : Finset (E M N)) (J : Term M N) :
    v.accept marked J.clean ↔ v.accept marked J := by
  simp (config := {contextual := true}) only [View.accept,DenseOK,Term.clean,ite_true]

lemma View.accept_mono (v : View M N) {A B : Finset (E M N)} (h : A ⊆ B)
    {J : Term M N} (hp : v.accept B J) : v.accept A J :=
  ⟨hp.1.mono (sdiff_subset_sdiff Subset.rfl h),hp.2⟩

/-- An exact expression for the input derived from the true prefix.
Membership in E and U is used only at earlier answers. -/
def observed (ρ : Restriction M N m n)
    (image : Finset (E M N)) (Eset U : Finset (E m n)) (old : List (Step m n)) : View M N :=
  ⟨image, (cmts old).map ρ.edge, ((centersAux old.reverse).map ρ.vertex).toFinset,
    (logP old).map ρ.edge, (logP old ∩ Eset ∩ U).map ρ.edge,
    ((logP old ∩ Eset) \ U).map ρ.edge⟩

lemma observed_remaining (ρ : Restriction M N m n)
    (image : Finset (E M N)) (Eset U : Finset (E m n)) (old : List (Step m n)) :
    (observed ρ image Eset U old).remaining =
    peel image ((cmts old).map ρ.edge) ((centersAux old.reverse).map ρ.vertex) := by
  ext e
  simp [observed,View.remaining,peel]

theorem visible_test (ρ : Restriction M N m n)
    (image : Finset (E M N)) (Eset U : Finset (E m n)) (old : List (Step m n))
    (seg Fi Mk : Finset (E m n))
    (hpeel : peel image ((cmts old).map ρ.edge) ((centersAux old.reverse).map ρ.vertex) =
      ρ.extend (seg ∪ Fi)) (J : Term M N) :
    (observed ρ image Eset U old).accept (Mk.map ρ.edge) J ↔
      passMFull ρ Eset U (logP old) seg ∅ Fi Mk J := by
  rw [View.accept, observed_remaining,hpeel,passMFull,denseD,Finset.union_empty,ρ.extend_sdiff,
    union_comm (logP old ∩ Eset ∩ U),ρ.extend_union (seg ∪ Fi) (logP old ∩ Eset ∩ U),union_comm (logP old),ρ.extend_union (seg ∪ Fi) (logP old)]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  change (∀ e ∈ ((logP old ∩ Eset) \ U).map ρ.edge, ∀ w ∈ J.H, At w e → e ∉ J.A w) ↔ _
  constructor
  · intro h e he hE hU
    exact h _ (mem_map.mpr ⟨e,mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,hE⟩,hU⟩,rfl⟩)
  · intro h e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨hf,hU⟩ := mem_sdiff.mp hf
    exact h f (mem_inter.mp hf).1 (mem_inter.mp hf).2 hU

/-- The marked test returns a specific entry in the filtered list, even
when the same restricted term occurs repeatedly with different sources. -/
lemma first_clean_at {p : Term M N → Prop} (ρ : Restriction M N m n)
    (hal : ∀ X, p X → Alive ρ X) :
    ∀ (xs : List (Term M N)) (a j : ℕ) (Y : Term M N),
      firstPassB p xs a = some (j,Y) →
      (xs.filter fun X => decide (Alive ρ X))[((xs.take (j-a)).filter fun X => decide (Alive ρ X)).length]? = some Y := by
  intro xs
  induction xs with
  | nil => intro a j Y h; simp [firstPassB] at h
  | cons X xs ih =>
    intro a j Y h
    rw [firstPassB] at h
    split at h
    · rename_i hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [hal _ hp]
    · have hj := firstPassB_ge p xs _ _ _ h
      rw [show j-a = j-(a+1)+1 by omega,List.take_succ_cons]
      by_cases ha : Alive ρ X <;> simpa [List.filter_cons,ha] using ih (a+1) j Y h

theorem clean_scan (v : View M N) (marked : Finset (E M N))
    (p : Term M N → Prop) (h : ∀ J, v.accept marked J ↔ p J) :
    ∀ (xs : List (Term M N)) (a : ℕ),
    firstPassB (v.accept marked) (xs.map Term.clean) a =
      (firstPassB p xs a).map fun z => (z.1,z.2.clean) := by
  intro xs
  induction xs with
  | nil => intro a; rfl
  | cons X xs ih =>
    intro a
    by_cases hx : p X <;> simp [firstPassB,v.accept_clean,h,hx,ih]

end TheoremP.Mobius.Stage.Ordinary
