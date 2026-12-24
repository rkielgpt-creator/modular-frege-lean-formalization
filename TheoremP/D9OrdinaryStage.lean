module

public import TheoremP.D9OrdinaryScan
public import TheoremP.D9Unhit

@[expose] public section

/-!
# Identifying a tagged entry at an actual ordinary-stage marker

The same original list is used on every restriction. The conclusion gives
the cleaned entry at the *filtered* index in the log. In particular, two
different restrictions need not have the same number of earlier live terms.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred

variable {m n b : ℕ} {γ : Type} {r : ℕ}

open ModFrege TheoremP.Mobius.NetData in
theorem net_avoids {p d a : ℕ} {σ : Type} [Fintype γ] [LinearOrder γ]
    (G : Net p σ γ d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m) (Hb : γ → Finset (Vtx (m+b) m)) :
    ∀ j, ∀ J ∈ netBaseD G g τ Hb j, CAvoidH J := by
  intro j J hJ
  obtain ⟨s, _,rfl⟩ := netBaseD_unhit G g τ Hb j J hJ
  exact CAvoidH_termOf _ _

variable (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))

def fixedList (r : ℕ) (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5 * 2^r + 2)) :=
  Leaves.oddFN (2^r) (Lb i.1) i.2

def tagged (ρ : Restriction (m+b) m (n+b) n) :=
  Leaves.oddFN (2^r) ((Lb i.1).map (c.mark ρ)) i.2

lemma tagged_avoids (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (ρ : Restriction (m+b) m (n+b) n) : ∀ J ∈ tagged c Lb i ρ, CAvoidH J := by
  apply oddFN_CAvoidH
  intro J hJ
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hJ
  exact hL _ K hK

/-- The live-list position is the position actually logged by the tree. -/
def sourceAt (ρ : Restriction (m+b) m (n+b) n) (j : ℕ) :=
  ((c.originals r Lb i ρ)[j]?).map Term.clean

/-- Local marks computed from the actual run. These are encoder data. -/
def localMarks {a d : ℕ} (Eset U : Finset (E a d)) (fam : List (Term a d))
    (wl : List (Step a d)) (l : List (Vtx a d)) (pre suf : List (Step a d)) :=
  marks Eset U (logP suf) (cmts pre) ∅
    (fictSet (centersAux wl.reverse) l (centersAux suf.reverse).length)
      ⟨logP suf,∅,0,[],[]⟩ fam

theorem at_snapshot (hL : ∀ j, ∀ J ∈ Lb j, CAvoidH J)
    (ρ : Restriction (m+b) m (n+b) n) (Eset U : Finset (E (n+b) n)) (k : ℕ)
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n))
    {x : State (n+b) n}
    (hx : x ∈ treeSt Eset U k (c.family r Lb i ρ) query sat (k+1) ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E (n+b) n)} (hT : T ∈ allSupports k x.P x.B)
    {l : List (Vtx (n+b) n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ (c.family r Lb i ρ) x.log (ends T)).slots.length
      (s₀ (c.family r Lb i ρ) x.log (ends T)))
    {pre suf : List (Step (n+b) n)} {j : ℕ} (hs : x.log = pre ++ .stage j :: suf) :
    let image := ρ.extend (cmts x.log ∪ fictSet (centersAux x.log.reverse) l 0)
    let M := localMarks Eset U (c.family r Lb i ρ) x.log l pre suf
    let v := observed ρ image Eset U suf
    ∃ q Y, v.scan (M.map ρ.edge) (fixedList r Lb i) = some (q,Y) ∧
      sourceAt c Lb i ρ j = some Y := by
  intro image M v
  let Fi := fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length
  let Fb := tagged c Lb i ρ
  let p := passMFull ρ Eset U (logP suf) (cmts pre) ∅ Fi M
  have hsp : x.log = (pre ++ [.stage j]) ++ suf := by
    simpa only [List.append_assoc,List.singleton_append] using hs
  have hp : peel image ((cmts suf).map ρ.edge) ((centersAux suf.reverse).map ρ.vertex) =
      ρ.extend (cmts pre ∪ Fi) := by
    simpa only [cmts_concat,cmts,Finset.union_empty] using
      peel_tree ρ Eset U _ k query sat hx hT hl hsp
  obtain ⟨_,_,q,X,hscan,_,_,hj⟩ := stage_identified_tree ρ Fb Eset U k query sat (k+1)
    hx (tagged_avoids c Lb i hL ρ) hT hl hs
  change firstPassB p Fb 0 = some (q,X) at hscan
  refine ⟨q,X.clean,?_,?_⟩
  · have hv : ∀ J, v.accept (M.map ρ.edge) J ↔ p J :=
      visible_test ρ image Eset U suf _ _ _ hp
    have heq : Fb.map Term.clean = (fixedList r Lb i).map Term.clean :=
      c.clean_oddFN ρ (2^r) i.2 (Lb i.1)
    rw [View.scan, ← heq, clean_scan v _ p hv, hscan]
    rfl
  · have ha : ∀ Y, p Y → Alive ρ Y := fun Y h => by
      by_contra hY
      exact killed_not_passMFull ρ Y hY _ _ _ _ _ _ _ h
    have hat := first_clean_at ρ ha Fb 0 q X hscan
    rw [Nat.sub_zero] at hat
    rw [sourceAt,hj]
    exact congrArg (Option.map Term.clean) hat

end TheoremP.Mobius.Stage.Ordinary
