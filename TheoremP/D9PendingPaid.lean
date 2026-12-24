module

public import TheoremP.D9LaterMarks
public import TheoremP.D9PaidWord

@[expose] public section

/-!
# Pending centers from the common word at an actual stage marker

Read a prefix through the ordinary marker for the current frame. The
future part of the run can only disclose centers in later frames. Thus
the reader already knows every mark needed for the current frame.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 1600000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t

def pendingFrom {M N : ℕ} (ht : 0 < t) (hj : 2^20*t ≤ j)
    (xs : List (Term M N)) (vs : List (View M N)) (w : SplitWord j N₂ L t)
    (past : Finset (Vtx M N)) :=
  (readPrefix ht hj xs vs w).map (fun a => a.2.2 \ past)

theorem pending_paid {ht : 0 < t} {hj : 2^20*t ≤ j}
    (y : Y) (hy : eligible y) {bs : List (List (MarkDigit t))} {R : Finset Full}
    {w : SplitWord j N₂ L t} (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (pre fs : List Frm) (f : Frm)
    {lookup : Term (n+b) n → ι} {family : List (Term (n+b) n)}
    (ha : Aligned lookup family (events y.1.1 (wit y.1).log) (pre ++ f::fs))
    (ho : Ordered (pre ++ f::fs)) :
    ∃ pending,
      pendingFrom ht hj (fixedList r Lb i)
        ((views ks k D c Lb i query sat word bit y).take (pre.length+1)) w
        (collect pre).toFinset = some pending ∧
      pending ⊆ (collect (f::fs)).toFinset ∧
      pending ∩ f.cs.toFinset = R.image (oriented y) ∩ f.cs.toFinset := by
  obtain ⟨C,_,hs,hread⟩ := hr (pre.length+1)
  obtain ⟨hR,hC,_,_⟩ := hs.cost
  obtain ⟨tail,hsize,hoff⟩ := later_offset y.1.1 _ pre fs f ha
  have hnew : R \ C ⊆ future ks k D c Lb i query sat y tail := by
    apply hs.new_subset
    intro p hp e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    obtain ⟨u,hv,hz,hu,heq⟩ := (mem_filter.mp hx).2
    refine mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,u,hv,hz,?_,heq⟩,rfl⟩
    refine le_trans ?_ hu
    rw [centersAux_reverse,centersAux_reverse,List.length_reverse,List.length_reverse]
    exact hoff p hp
  have hc : ((cs) y).map y.1.1.vertex = collect (pre ++ f::fs) := by
    change (centersAux (wit y.1).log.reverse).map _ = _
    rw [centersAux_reverse]
    exact (events_labels _ _).symm.trans ha.labels
  have hspl : pre ++ f::fs = (pre ++ [f]) ++ fs := by simp
  have htime : (R \ C).image (oriented y) ⊆ (collect fs).toFinset := by
    have help := marked_future ks k D c Lb i query sat y hy ((pre ++ [f]) ++ fs)
      (pre ++ [f]).length tail (hc.trans (congrArg collect hspl)) (by
        rw [centersAux_reverse,List.length_reverse,List.take_left,hsize]) _ hnew
    rwa [List.drop_left] at help
  have hm := marked_mem ks k D c Lb i query sat y hy R hR
  rw [hc] at hm
  have hcur : R.image (oriented y) ∩ f.cs.toFinset ⊆ C.image (oriented y) := by
    have hdis := ordered_disjoint (pre ++ [f]) fs (hspl ▸ ho)
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp h₁
    by_cases h : e ∈ C
    · exact mem_image.mpr ⟨e,h,rfl⟩
    · exfalso
      apply Finset.disjoint_left.mp hdis _ (htime (mem_image.mpr ⟨e,mem_sdiff.mpr ⟨he,h⟩,rfl⟩))
      simp only [collect,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.toFinset_append]
      exact mem_union_right _ h₂
  refine ⟨C.image (oriented y) \ (collect pre).toFinset,?_,
    pending_at pre fs f ho _ _ hm (image_mono _ hC) hcur⟩
  rw [pendingFrom,hread,Option.map_some]

end TheoremP.Mobius.Stage.Ordinary
