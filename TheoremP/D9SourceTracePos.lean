module

public import TheoremP.D9SourceTrace

@[expose] public section

/-!
# Locating a class frame in the raw reverse log

At any replay prefix the stage index is recovered from a genuine
marker of the witness. No uniqueness of pulled terms is assumed.
The center list before the marker fixes the offset of all class slots.
The segment after the marker has exactly this frame's centers and no
other stage marker. Tests, cuts, and commitments do not emit centers.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame.Source
open Finset Classical Matching Deferred

variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "LocalT" => Term (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t
local notation "Ev" => ℕ ⊕ Orig
local notation "Log" => List (Step (n+b) n)

def starLabel : Ev → Option Orig
  | .inr w => some w
  | .inl _ => none

lemma labels_of_cs (xs : List Orig) :
    (xs.map (Sum.inr (α := ℕ))).filterMap starLabel = xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.map_cons,List.filterMap_cons,starLabel,ih]

def project (ρ : Rs) : Step (n+b) n → Option Ev
  | .stage i => some (.inl i)
  | .star w _ => some (.inr (ρ.vertex w))
  | _ => none

lemma project_events (ρ : Rs) (l : Log) : l.reverse.filterMap (project ρ) = events ρ l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [List.reverse_cons,List.filterMap_append,ih,project,events]

lemma events_labels (ρ : Rs) (l : Log) :
    (events ρ l).filterMap starLabel = (centersAux l).reverse.map ρ.vertex := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [events,centersAux,List.filterMap_append,starLabel,ih]

variable {lookup : Term (n+b) n → ι} {family : List (Term (n+b) n)}

lemma Aligned.labels {ds : List Ev} {fs : List Frm} (h : Aligned lookup family ds fs) :
    ds.filterMap starLabel = collect fs := by
  induction h with
  | nil => rfl
  | cut _ => rfl
  | frame _ _ _ ih =>
    simp only [List.filterMap_cons,starLabel,List.filterMap_append,labels_of_cs,ih]
    rfl

theorem Aligned.segment (pre fs : List Frm) (f : Frm) (ds : List Ev)
    (h : Aligned lookup family ds (pre ++ f::fs)) :
    ∃ (u : List Ev) (i : ℕ) (J : LocalT) (v : List Ev),
      ds = u ++ .inl i :: (f.cs.map Sum.inr ++ v) ∧
      u.length = pre.length + (collect pre).length ∧
      u.filterMap starLabel = collect pre ∧
      family[i]? = some J ∧ lookup J = f.src ∧ Aligned lookup family v fs := by
  induction pre generalizing ds with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | frame hf hs hr => exact ⟨[],_,_,_,rfl,rfl,rfl,hf,hs,hr⟩
  | cons g pre ih =>
    rw [List.cons_append] at h
    cases h with
    | @frame k K _ tail _ _ _ ht =>
      obtain ⟨u,i,J,v,rfl,hu,hl,hf,hs,hr⟩ := ih _ ht
      refine ⟨.inl k :: (g.cs.map Sum.inr ++ u),i,J,v,?_,?_,?_,hf,hs,hr⟩
      · simp only [List.cons_append,List.append_assoc]
      · simp only [List.length_cons,List.length_append,List.length_map,hu,collect,List.flatMap_cons]
        omega
      · simp only [List.filterMap_cons,starLabel,List.filterMap_append,labels_of_cs,hl]
        rfl

/-- Exact decomposition of the actual step list. The prefix of events
contains one marker for each previous frame. The following segment
may include steps erased by the projection. -/
lemma raw_split (ρ : Rs) (l : Log) (u v : List Ev) (i : ℕ) (cs : List Orig)
    (h : events ρ l = u ++ .inl i :: (cs.map Sum.inr ++ v)) :
    ∃ older seg later : Log, l = later ++ seg ++ .stage i :: older ∧
      events ρ older = u ∧ events ρ seg = cs.map Sum.inr ∧ events ρ later = v := by
  rw [← project_events] at h
  obtain ⟨a,d,had,ha,hd⟩ := List.filterMap_eq_append_iff.mp h
  obtain ⟨z,s,e,hze,hz,hs,he⟩ := List.filterMap_eq_cons_iff.mp hd
  obtain ⟨q,r,hqr,hq,hr⟩ := List.filterMap_eq_append_iff.mp he
  have hs' : s = .stage i := by cases s <;> simp_all only [project,Option.some.injEq,
    Sum.inl.injEq,reduceCtorEq]
  have hz' := List.filterMap_eq_nil_iff.mpr hz
  refine ⟨(a++z).reverse,q.reverse,r.reverse,?_,?_,?_,?_⟩
  · have hl := congrArg List.reverse had
    simpa [hze,hs',hqr,List.reverse_append,List.reverse_cons,List.append_assoc] using hl
  · rw [← project_events,List.reverse_reverse,List.filterMap_append,hz',List.append_nil,ha]
  · rw [← project_events,List.reverse_reverse,hq]
  · rw [← project_events,List.reverse_reverse,hr]

/-- Both sides of the discovered frame, including its slot offset and
the exact unprocessed suffix of the star stream. -/
theorem Aligned.position (ρ : Rs) (l : Log) (pre fs : List Frm) (f : Frm)
    (h : Aligned lookup family (events ρ l) (pre ++ f::fs)) :
    ∃ (older seg later : Log) (i : ℕ) (J : LocalT),
      l = later ++ seg ++ .stage i :: older ∧ family[i]? = some J ∧ lookup J = f.src ∧
      (events ρ older).length = pre.length + (collect pre).length ∧
      (centersAux older).reverse.map ρ.vertex = collect pre ∧
      (centersAux older).length = (collect pre).length ∧
      events ρ seg = f.cs.map Sum.inr ∧
      (centersAux seg).reverse.map ρ.vertex = f.cs ∧
      (centersAux later).reverse.map ρ.vertex = collect fs ∧
      Aligned lookup family (events ρ later) fs := by
  obtain ⟨u,i,J,v,hd,hu,hl,hf,hs,hr⟩ := Aligned.segment _ _ _ _ h
  obtain ⟨a,q,r,hlog,ha,hq,hr'⟩ := raw_split ρ l u v i f.cs hd
  have hpre : (centersAux a).reverse.map ρ.vertex = collect pre := by
    rw [← events_labels,ha,hl]
  refine ⟨a,q,r,i,J,hlog,hf,hs,?_,hpre,?_,hq,?_,?_,?_⟩
  · rw [ha,hu]
  · simpa using congrArg List.length hpre
  · rw [← events_labels,hq,labels_of_cs]
  · rw [← events_labels,hr',hr.labels]
  · rwa [hr']

end TheoremP.Mobius.Stage.ClassFrame.Source
