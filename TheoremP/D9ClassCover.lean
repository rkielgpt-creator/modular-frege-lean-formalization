module

public import TheoremP.D9BlockCollision

@[expose] public section

/-!
# Iterating the class step

Synchronizing the next block after identical decoded prefixes gives
one-sided coverage of the entire class stream by induction.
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

variable {R T T' E₁ E₂ U₁ U₂ : Finset (E (m+b) m)} {d d' : Feed m b t}

def observations (T E₀ U : Board) (xs : List Frm) :=
  xs.map fun f =>
    let C := f.cs.toFinset
    let A := classAnswers T C
    (C,A,A ∩ E₀,A ∩ U)

def NextBlock (T E₁ U₁ T' E₂ U₂ : Board) (d d' : Feed m b t)
    (xs ys : List Frm) : Prop :=
  ∀ (pre pre' : List Frm) (f : Frm) (fs tail' : List Frm),
    xs = pre ++ f::fs → ys = pre' ++ tail' →
    (collect pre).length = (collect pre').length →
    observations T E₁ U₁ pre = observations T' E₂ U₂ pre' →
    ∃ (g : Frm) (gs : List Frm) (p : Finset Orig), tail' = g::gs ∧
      f.cs.length = g.cs.length ∧ f.z = g.z ∧ f.src = g.src ∧
      p ⊆ (collect (f::fs)).toFinset ∧ p ∩ f.cs.toFinset = d.marked ∩ f.cs.toFinset ∧
      p ⊆ (collect (g::gs)).toFinset ∧ p ∩ g.cs.toFinset = d'.marked ∩ g.cs.toFinset

variable [NeZero N₂] {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t}
    {xs ys : List (ClassFrame Jt θ t)} {r r' : Fin j → ChronoField} {u v : Fin j → ℕ}

/-- The next-step condition supplies no current answers. They come
from the common word and the common augmented board. -/
theorem BlockReads.cover (h : BlockReads ht hj w R T E₁ U₁ d xs r u)
    (h' : BlockReads ht hj w R T' E₂ U₂ d' ys r' v)
    (step : NextBlock T E₁ U₁ T' E₂ U₂ d d' xs ys) :
    classAnswers T (collect xs).toFinset ⊆ T' := by
  suffices go : ∀ (fs pre pre' tail' : List Frm),
      xs = pre ++ fs → ys = pre' ++ tail' →
      (collect pre).length = (collect pre').length →
      observations T E₁ U₁ pre = observations T' E₂ U₂ pre' →
      classAnswers T (collect fs).toFinset ⊆ T' by
    exact go xs [] [] ys rfl rfl rfl rfl
  intro fs
  induction fs with
  | nil =>
    intro _ _ _ _ _ _ _ e he
    obtain ⟨_,w,hw,_⟩ := mem_filter.mp he
    simp [collect] at hw
  | cons f fs ih =>
    intro pre pre' tail' hx hy ho hp
    obtain ⟨g,gs,p,rfl,ha,hz,hs,hs₁,he₁,hs₂,he₂⟩ := step pre pre' f fs tail' hx hy ho hp
    have hy₁ := h
    have hy₂ := h'
    rw [hx] at hy₁
    rw [hy] at hy₂
    obtain ⟨hc,hA,hE,hU⟩ := hy₁.agree hy₂ ho ha hz hs p hs₁ he₁ hs₂ he₂
    have ho' : (collect (pre ++ [f])).length = (collect (pre' ++ [g])).length := by
      simp only [collect,List.flatMap_append,List.length_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      exact congrArg₂ Nat.add ho ha
    have hp' : observations T E₁ U₁ (pre ++ [f]) =
        observations T' E₂ U₂ (pre' ++ [g]) := by
      unfold observations at hp ⊢
      rw [List.map_append,List.map_append,hp,List.map_singleton,List.map_singleton]
      dsimp only
      rw [hE,hU,hA,hc]
    have rem := ih (pre ++ [f]) (pre' ++ [g]) gs (by simpa using hx) (by simpa using hy) ho' hp'
    intro e he
    obtain ⟨hT,x,hx',hat⟩ := mem_filter.mp he
    change x ∈ (f.cs ++ collect fs).toFinset at hx'
    rw [List.toFinset_append] at hx'
    rcases mem_union.mp hx' with h₁ | h₂
    · have he' : e ∈ classAnswers T f.cs.toFinset := by
        unfold classAnswers
        exact mem_filter.mpr ⟨hT,x,h₁,hat⟩
      rw [hA] at he'
      exact (mem_filter.mp he').1
    · apply rem
      unfold classAnswers
      exact (mem_filter.mpr ⟨hT,x,h₂,hat⟩)

/-- Every tag-zero edge on the chosen support is among the answers
covered above. The hidden order inside a class is immaterial. -/
theorem star_in_answers (ρ : Rs) {A : Finset (E (n+b) n)} {l : List (Step (n+b) n)}
    (hat : ∀ p ∈ starPairs l, At p.1 p.2)
    (hc : (centersAux l).reverse.map ρ.vertex = collect xs)
    (bit : E (n+b) n → Bool) (rest : E (n+b) n → Fin 4 × Bool)
    (hr : ∀ e, (rest e).1 ≠ 0) (e : E (n+b) n) (he : e ∈ A)
    (h : (tagOf l bit rest e).1 = 0) :
    ρ.edge e ∈ classAnswers (A.map ρ.edge) (collect xs).toFinset := by
  have hs : e ∈ logStars l.reverse := by
    by_contra hn
    rw [tagOf,ite_eq_right hn] at h
    exact hr e h
  rw [logStars_reverse,List.mem_reverse,logStars_eq] at hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  unfold classAnswers
  apply Finset.mem_filter.mpr
  constructor
  · exact mem_map.mpr ⟨_,he,rfl⟩
  refine ⟨ρ.vertex p.1,?_,(ρ.incident _ _).2 (hat _ hp)⟩
  rw [← hc,List.mem_toFinset]
  apply List.mem_map_of_mem
  rw [List.mem_reverse,centersAux_eq]
  exact List.mem_map_of_mem hp

end TheoremP.Mobius.Stage.ClassFrame
