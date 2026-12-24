module

public import TheoremP.D9ResidualRoles
public import TheoremP.D9ChronoMeta

@[expose] public section

/-!
# One chronological position per element of the support

Select all positive answers and just the absences in T minus P. This
rule matters if a terminal block reveals an edge earlier found absent.
In that case the positive event owns the position. The proof combines
the two separate no-repetition results for positive answers and tests.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Chrono
open Finset Classical Matching Deferred
variable {m n : ℕ}

def selected (Q : Finset (E m n)) (s : Step m n) : Option (E m n) :=
  match s with
  | .absent e => if e ∈ Q then some e else none
  | _ => actualEdge s

lemma local_choice (Q : Finset (E m n)) (s : Step m n) (e : E m n) :
    selected Q s = some e ↔
      actualEdge s = some e ∨ Tested.trial s = some e ∧ e ∈ Q := by
  cases s <;> simp [selected,actualEdge,Tested.trial]
  all_goals grind

lemma selected_mem (Q : Finset (E m n)) (e : E m n) (l : List (Step m n)) :
    e ∈ l.filterMap (selected Q) ↔
      e ∈ l.filterMap actualEdge ∨ e ∈ l.filterMap Tested.trial ∧ e ∈ Q := by
  simp only [List.mem_filterMap,local_choice]
  constructor
  · rintro ⟨s,h,h'|⟨h',hq⟩⟩
    · exact Or.inl ⟨s,h,h'⟩
    · exact Or.inr ⟨⟨s,h,h'⟩,hq⟩
  · rintro (⟨s,h,h'⟩ | ⟨⟨s,h,h'⟩,hq⟩)
    · exact ⟨s,h,Or.inl h'⟩
    · exact ⟨s,h,Or.inr ⟨h',hq⟩⟩

private lemma tail_nodup {s : Step m n} {l : List (Step m n)}
    {f : Step m n → Option (E m n)} (h : ((s::l).filterMap f).Nodup) :
    (l.filterMap f).Nodup := by
  rw [List.filterMap_cons] at h
  split at h
  · exact h
  · exact (List.nodup_cons.1 h).2

private lemma head_ne {s : Step m n} {l : List (Step m n)}
    {f : Step m n → Option (E m n)} (h : ((s::l).filterMap f).Nodup)
    {e : E m n} (hf : f s = some e) : e ∉ l.filterMap f := by
  simp only [List.filterMap_cons,hf,List.nodup_cons] at h
  exact h.1

lemma selected_nodup (Q : Finset (E m n)) (l : List (Step m n))
    (ha : (l.filterMap actualEdge).Nodup) (hb : (l.filterMap Tested.trial).Nodup)
    (hd : ∀ e ∈ l.filterMap actualEdge, e ∉ Q) :
    (l.filterMap (selected Q)).Nodup := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hsub : ∀ e ∈ l.filterMap actualEdge, e ∉ Q := by
      intro e he
      obtain ⟨s',hs',he'⟩ := List.mem_filterMap.1 he
      exact hd e (List.mem_filterMap.2 ⟨s', List.mem_cons_of_mem _ hs',he'⟩)
    have hn := ih (tail_nodup ha) (tail_nodup hb) hsub
    rw [List.filterMap_cons]
    cases hs : selected Q s with
    | none => exact hn
    | some e =>
      refine List.nodup_cons.2 ⟨?_,hn⟩
      intro he
      rcases (local_choice _ _ _).1 hs with h | ⟨h,hq⟩
      · rcases (selected_mem _ _ _).1 he with h' | ⟨_,hq⟩
        · exact head_ne ha h h'
        · exact hd e (List.mem_filterMap.2 ⟨s,List.mem_cons_self,h⟩) hq
      · rcases (selected_mem _ _ _).1 he with h' | ⟨h',_⟩
        · exact hsub e h' hq
        · exact head_ne hb h h'

def sequence (T : Finset (E m n)) (l : List (Step m n)) : List (E m n) :=
  (l.filterMap (selected (T \ logP l))).reverse

theorem sequence_tree (Eset U : Finset (E m n)) (k : ℕ) (fam : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {x : State m n} (hx : x ∈ treeSt Eset U k fam query sat (k+1) ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E m n)} (ht : T ∈ allSupports k x.P x.B) :
    (sequence T x.log).Nodup ∧ (sequence T x.log).toFinset = T ∧
      (sequence T x.log).length = T.card := by
  have ha := Actual.treeSt_ind Eset U k fam query sat _ _ (by simp [actualOK]) x hx
  have hb := Tested.treeSt_ind Eset U k fam query sat _ _ (by simp [Tested.Good]) x hx
  have hp := (root_inv _ _ _ _ _ _ _ hx).1.1
  have hn : (sequence T x.log).Nodup := by
    rw [sequence,← hp,List.nodup_reverse]
    apply selected_nodup _ _ ha.2 hb.1
    intro e he hq
    exact (mem_sdiff.1 hq).2 (ha.1 ▸ List.mem_toFinset.2 he)
  have hm : (sequence T x.log).toFinset = T := by
    ext e
    rw [sequence,← hp,List.mem_toFinset,List.mem_reverse,selected_mem,
      ← List.mem_toFinset,ha.1,mem_sdiff]
    constructor
    · exact fun h => h.elim (fun he => (mem_allSupports_iff ht).2.2 he) (fun he => he.2.1)
    · intro he
      by_cases h : e ∈ x.P
      · exact Or.inl h
      refine Or.inr ⟨?_,he,h⟩
      obtain ⟨B,hB,rfl⟩ := mem_image.1 (mem_filter.1 ht).1
      exact List.mem_toFinset.1 (hb.2.1 (mem_filter.1
        (mem_powerset.1 hB ((mem_union.1 he).resolve_left h))).1)
  exact ⟨hn,hm,by rw [← List.toFinset_card_of_nodup hn,hm]⟩

end TheoremP.Mobius.Stage.Chrono
