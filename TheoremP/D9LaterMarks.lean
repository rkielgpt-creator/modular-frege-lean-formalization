module

public import TheoremP.D9PaidPrefix
public import TheoremP.D9MarkBudgetTiming

@[expose] public section

/-!
# A correction made after a class block cannot mark one of its centers

The raw witness log is in reverse order. The itinerary is chronological.
Identify precisely the drop index separating the current and later
markers. This argument includes empty blocks and the dangling marker
of a cut in the commitment phase.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred ClassFrame ClassFrame.Source

variable {M N Q m b n t : ℕ} {α ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t
local notation "Log" => List (Step (n+b) n)
local notation "Rs" => Restriction (m+b) m (n+b) n

theorem Run.new_subset {xs : List (Term M N)} {view : α → View M N}
    {src : α → Option (Term M N)} {live : α → Finset (E M N)}
    {center : E M N → Vtx M N} {B A R : Finset (E M N)}
    {ps : List α} {bs : List (List (Fin Q × Bool))}
    (h : Run xs view src live center B ps A bs R)
    (T : Finset (E M N)) (ht : ∀ p ∈ ps, live p ⊆ T) : R \ A ⊆ T := by
  induction h with
  | nil => simp
  | @cons p ps A C R ds bs X _ _ _ hwin _ _ ih =>
    intro e he
    obtain ⟨hr,ha⟩ := mem_sdiff.mp he
    by_cases hC : e ∈ C
    · exact ht p List.mem_cons_self (hwin (mem_sdiff.mpr ⟨hC,ha⟩))
    · exact ih (fun p hp => ht p (List.mem_cons_of_mem _ hp)) (mem_sdiff.mpr ⟨hr,hC⟩)

lemma length_events (ρ : Rs) (l : Log) :
    (events ρ l).length = (itinerary l).length + (centersAux l).length := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [events,itinerary,centersAux,ih] <;> omega

lemma itinerary_suffix (tail later : List (Step M N)) :
    ∃ ps, itinerary (later ++ tail) = itinerary tail ++ ps ∧
      ∀ p ∈ ps, ∃ z, p.2 = z ++ tail := by
  induction later with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons s l ih =>
    obtain ⟨ps,he,hp⟩ := ih
    cases s <;> try exact ⟨ps,he,hp⟩
    rename_i i
    refine ⟨ps ++ [(i,l ++ tail)],by simp [itinerary,he],?_⟩
    intro p hm
    rcases List.mem_append.mp hm with h | h
    · exact hp _ h
    · rw [List.mem_singleton] at h
      subst p
      exact ⟨l,rfl⟩

theorem later_offset (ρ : Rs) (l : Log) (pre fs : List Frm) (f : Frm)
    {lookup : Term (n+b) n → ι} {family : List (Term (n+b) n)}
    (ha : Aligned lookup family (events ρ l) (pre ++ f::fs)) :
    ∃ tail : Log, (centersAux tail).length = (collect (pre ++ [f])).length ∧
      ∀ p ∈ (itinerary l).drop (pre.length+1),
        (centersAux tail).length ≤ (centersAux p.2).length := by
  obtain ⟨old,seg,late,i,J,hl,_,_,ho,_,hoc,hs,hcs,_,_⟩ :=
    Aligned.position ρ l pre fs f ha
  let tail := seg ++ Step.stage i :: old
  have hlen : (centersAux seg).length = f.cs.length := by simpa using congrArg List.length hcs
  have htc : (centersAux tail).length = (collect (pre ++ [f])).length := by
    simp [tail,centersAux_append,centersAux,collect,hlen,hoc,add_comm]
  have ht : (itinerary tail).length = pre.length + 1 := by
    have he := length_events ρ old
    have he' := length_events ρ seg
    rw [ho,hoc] at he
    rw [hs,List.length_map,hlen] at he'
    have hz : (itinerary seg).length = 0 := by omega
    have hx : ∀ a z : Log, (itinerary (a ++ z)).length =
        (itinerary a).length + (itinerary z).length := by
      intro a z
      induction a with
      | nil => simp [itinerary]
      | cons s a ih => cases s <;> simp [itinerary,ih]; omega
    unfold tail
    rw [hx,hz]
    simp [itinerary]
    omega
  refine ⟨tail,htc,?_⟩
  obtain ⟨ps,he,hp⟩ := itinerary_suffix tail late
  rw [hl,List.append_assoc,← ht]
  change ∀ p ∈ (itinerary (late ++ tail)).drop (itinerary tail).length, _
  rw [he,List.drop_left]
  intro p h
  obtain ⟨z,hz⟩ := hp p h
  rw [hz,centersAux_append z tail,List.length_append]
  exact Nat.le_add_left _ _

end TheoremP.Mobius.Stage.Ordinary
