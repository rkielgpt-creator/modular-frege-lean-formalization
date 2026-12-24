module

public import TheoremP.D9SourceTracePos
public import TheoremP.D9ClassCodec

@[expose] public section

/-!
# Pending centers at a genuine stage marker

The decoder may already know some future marks. It discards the centers
previously read. If the disclosed marks include all marks of the current
block, this gives the precise hypotheses of the physical frame decoder.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame.Source
open Finset Classical Matching Deferred BlockCode

variable {m n b t j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "LocalT" => Term (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t
local notation "Log" => List (Step (n+b) n)

lemma ordered_disjoint (pre post : List Frm) (ho : Ordered (pre ++ post)) :
    Disjoint (collect pre).toFinset (collect post).toFinset := by
  induction pre with
  | nil => simp [collect]
  | cons g pre ih =>
    rw [List.cons_append] at ho
    obtain ⟨_,hl,ho⟩ := ho
    refine Finset.disjoint_left.mpr ?_
    intro x he hf
    rcases List.mem_append.mp (show x ∈ g.cs ++ collect pre from List.mem_toFinset.mp he)
      with hg | hp
    · apply hl x _ (g.selected (List.mem_toFinset.mpr hg))
      unfold collect
      rw [List.flatMap_append]
      exact List.mem_append_right _ (List.mem_toFinset.mp hf)
    · exact Finset.disjoint_left.mp (ih ho) (List.mem_toFinset.mpr hp) hf

lemma pending_at (pre fs : List Frm) (f : Frm) (ho : Ordered (pre ++ f::fs))
    (marked disclosed : Finset Orig)
    (hm : marked ⊆ (collect (pre ++ f::fs)).toFinset)
    (hsub : disclosed ⊆ marked) (hcur : marked ∩ f.cs.toFinset ⊆ disclosed) :
    let pending := disclosed \ (collect pre).toFinset
    pending ⊆ (collect (f::fs)).toFinset ∧
      pending ∩ f.cs.toFinset = marked ∩ f.cs.toFinset := by
  intro pending
  have hdis := ordered_disjoint _ _ ho
  constructor
  · intro x hx
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hx
    have h := hm (hsub hd)
    unfold collect at h
    rw [List.flatMap_append,List.toFinset_append] at h
    exact (mem_union.mp h).resolve_left hnot
  · refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hp,hf⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hsub (mem_sdiff.mp hp).1,hf⟩
    · have hf := (mem_inter.mp hx).2
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hcur hx,fun he => ?_⟩,hf⟩
      apply Finset.disjoint_left.mp hdis he
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hf))

/-- Read at the actual class offset with the mask of the term at the actual
stage marker. The only timing hypothesis on marks is that the current
block's marks have already been disclosed. -/
theorem Aligned.read_at (ρ : Rs) (l : Log) (pre fs : List Frm) (f : Frm)
    {lookup : Term (n+b) n → ι} {family : List (Term (n+b) n)}
    {ht : 0 < t} {hj : 2^20*t ≤ j} {w : SplitWord j N₂ L t} {r : Fin j → ChronoField}
    (h : Aligned lookup family (events ρ l) (pre ++ f::fs))
    (ho : Ordered (pre ++ f::fs)) (d : Feed m b t)
    (hr : Recover ht hj w d (pre ++ f::fs) r)
    (hm : d.marked ⊆ (collect (pre ++ f::fs)).toFinset)
    (disclosed : Finset Orig) (hsub : disclosed ⊆ d.marked)
    (hcur : d.marked ∩ f.cs.toFinset ⊆ disclosed) :
    ∃ (older seg later : Log) (i : ℕ) (J : LocalT),
      l = later ++ seg ++ .stage i :: older ∧ family[i]? = some J ∧ lookup J = f.src ∧
      (centersAux older).reverse.map ρ.vertex = collect pre ∧
      (centersAux seg).reverse.map ρ.vertex = f.cs ∧
      (centersAux later).reverse.map ρ.vertex = collect fs ∧
      Aligned lookup family (events ρ later) fs ∧
      decodeFrame ht w (readChrono ht hj w).2 (centersAux older).length
        f.cs.length f.z (lookup J) Jt θ
        (disclosed \ ((centersAux older).reverse.map ρ.vertex).toFinset) =
        some (f.cs.toFinset,fun i => d.bits ((centersAux older).length+i.val)) := by
  obtain ⟨a,q,z,i,J,hl,hJ,hs,_,ha,ha',_,hq,hz,hrest⟩ := Aligned.position ρ l pre fs f h
  refine ⟨a,q,z,i,J,hl,hJ,hs,ha,hq,hz,hrest,?_⟩
  obtain ⟨hin,he⟩ := pending_at _ _ _ ho _ _ hm hsub hcur
  rw [ha,ha',hs]
  exact hr.2.2 pre f fs rfl _ hin he

end TheoremP.Mobius.Stage.ClassFrame.Source
