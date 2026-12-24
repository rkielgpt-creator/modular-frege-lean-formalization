module

public import TheoremP.D9SplitStream

@[expose] public section

/-!
# Recovering the chronological class blocks of an actual support witness

The log omits the class parameters. The encoder recovers a compatible
decomposition from the same cut state chosen in supWit. For every block
its selected populations exclude all later centers. Coverage gives this
directly on a completed block. A discarded answer can interrupt only the
last block. Empty class blocks are retained.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "LocalS" => State (n+b) n
local notation "LocalT" => Term (n+b) n
local notation "LocalE" => Finset (E (n+b) n)
local notation "Rs" => Restriction (m+b) m (n+b) n

structure ClassFrame (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (t : ℕ) where
  src : ι
  F : Finset Orig
  cs : List Orig
  z : ℕ
  kind : z = 0 ∨ z = 50*t
  size : cs.length ≤ 100*t
  nd : cs.Nodup
  budget : ∑ i ∈ selFin Jt θ src F t (96*(cs.length+z)), freeCnt Jt θ src F i ≤
    2*(cs.length+z)
  selected : cs.toFinset ⊆ selectedPopulation
    (fun i : Fin (96*(cs.length+z)) => popO Jt θ src i)
    (selFin Jt θ src F t (96*(cs.length+z)))

namespace ClassFrame
local notation "Frm" => ClassFrame Jt θ t

def pops (f : Frm) (i : Fin (96*(f.cs.length+f.z))) := popO Jt θ f.src i
def sel (f : Frm) := selFin Jt θ f.src f.F t (96*(f.cs.length+f.z))
def picked (f : Frm) := selectedPopulation f.pops f.sel

def collect (fs : List Frm) := fs.flatMap ClassFrame.cs

def Ordered : List Frm → Prop
  | [] => True
  | f :: fs => (f.z = 0 ∨ fs = []) ∧ (∀ w ∈ collect fs, w ∉ f.picked) ∧ Ordered fs

variable {ρ : Restriction (m+b) m (n+b) n} {st y x : State (n+b) n}

/-- A witness suffix consists of complete blocks and at most one
interruption. Its centers were all free at entry. -/
def Trace (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (t : ℕ) (ρ : Rs)
    (st x : LocalS) : Prop :=
  ∃ fs : List (ClassFrame Jt θ t), Ordered fs ∧
    (centersAux x.log).reverse.map ρ.vertex =
      (centersAux st.log).reverse.map ρ.vertex ++ collect fs ∧
    ∀ w ∈ collect fs, w ∈ freeBoardO ρ st

lemma Trace.refl (st : LocalS) : Trace Jt θ t ρ st st :=
  ⟨[],trivial, by simp [collect],by simp [collect]⟩

private lemma free_mono (h : st.P ⊆ y.P) : freeBoardO ρ y ⊆ freeBoardO ρ st := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
  exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,fun e he => (mem_filter.mp hv).2 e (h he)⟩,rfl⟩

lemma Trace.skip (h : Trace Jt θ t ρ y x) (hp : st.P ⊆ y.P)
    (he : centersAux y.log = centersAux st.log) : Trace Jt θ t ρ st x := by
  obtain ⟨fs,ho,hl,hf⟩ := h
  rw [he] at hl
  exact ⟨fs,ho,hl,fun w hw => free_mono hp (hf w hw)⟩

def Continues (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (t : ℕ) (ρ : Rs)
    (K : LocalS → StList (n+b) n) := ∀ st, ∀ x ∈ K st, Trace Jt θ t ρ st x

variable {K : State (n+b) n → StList (n+b) n} (Eset U : Finset (E (n+b) n)) (k : ℕ)

lemma continues_commit (hK : Continues Jt θ t ρ K) : ∀ es,
    Continues Jt θ t ρ (fun st => commitSt es st K)
  | [] => hK
  | e :: es => by
    intro st x hx
    simp only [commitSt] at hx
    split at hx
    · exact continues_commit hK es st x hx
    · exact (continues_commit hK es _ x hx).skip (subset_insert _ _) rfl

lemma continues_end (hK : Continues Jt θ t ρ K) :
    Continues Jt θ t ρ (endBlockSt k K) := by
  intro st x hx
  simp only [endBlockSt,List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Trace.refl _
  split at hx
  · cases hx
  · exact (hK _ x hx).skip Subset.rfl rfl

lemma continues_sat (hK : Continues Jt θ t ρ K) : ∀ ws,
    Continues Jt θ t ρ (fun st => starBlockSt Eset true ws st K)
  | [] => hK
  | w :: ws => by
    intro st x hx
    simp only [starBlockSt] at hx
    split at hx
    · obtain ⟨e,_,hx⟩ := List.mem_flatMap.mp hx
      split_ifs at hx
      · rw [List.mem_singleton] at hx
        subst x
        exact (Trace.refl _).skip (subset_insert _ _) rfl
      · exact (continues_sat hK ws _ x hx).skip (subset_insert _ _) rfl
      · cases hx
    · exact continues_sat hK ws st x hx

lemma continues_test (hK : Continues Jt θ t ρ K) : ∀ es,
    Continues Jt θ t ρ (fun st => testBlockSt Eset k es st K)
  | [] => hK
  | e :: es => by
    intro st x hx
    have hnext := continues_end k (continues_test hK es)
    simp only [testBlockSt] at hx
    split at hx
    · exact continues_test hK es st x hx
    split at hx
    · exact (hnext {st with P := insert e st.P, log := .force e :: st.log} x hx).skip
        (subset_insert _ _) rfl
    split at hx
    · exact (hnext {st with B := insert e st.B, log := .absent e :: st.log} x hx).skip
        Subset.rfl rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact (hnext {st with B := insert e st.B, log := .absent e :: st.log} x hx).skip
        Subset.rfl rfl
    · exact (hnext {st with P := insert e st.P, log := .present e :: st.log} x hx).skip
        (subset_insert _ _) rfl

variable (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι)

set_option maxHeartbeats 1200000 in
lemma trace_class (hK : Continues Jt θ t ρ K) (J : LocalT)
    (hlen : (classQueryMS Jt src θ t ρ st J).length ≤ 100*t)
    (hx : x ∈ starBlockSt Eset false (classQueryMS Jt src θ t ρ st J) st K) :
    Trace Jt θ t ρ st x := by
  obtain ⟨y,l,z,hs,hend,hhalf⟩ := starBlockSt_budget Eset K _ st x t hlen hx
  let cs := (centersAux l).reverse.map ρ.vertex
  have hl : cs.length = l.length := by simp [cs,hs.length]
  have hk : z = 0 ∨ z = 50*t := hend.imp And.left And.left
  let f : Frm := {
    src := src ρ J
    F := freeBoardO ρ st
    cs := cs
    z := z
    kind := hk
    size := by rw [hl]; exact Nat.le_of_lt_succ (hs.terminalLength hlen)
    nd := List.Nodup.map ρ.vertex.injective (List.nodup_reverse.mpr hs.distinct)
    budget := by
      rw [hl]
      exact (selected_sum_query Jt src θ t ρ st J _).trans hhalf
    selected := by
      rw [hl]
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact pop_of_query Jt src θ t ρ st J (hs.fresh v (List.mem_reverse.mp hv)).1 hhalf }
  have hf : ∀ w ∈ f.cs, w ∈ freeBoardO ρ st := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(hs.fresh v (List.mem_reverse.mp hv)).2⟩,rfl⟩
  have he : (centersAux y.log).reverse.map ρ.vertex =
      (centersAux st.log).reverse.map ρ.vertex ++ f.cs := by
    rw [hs.log,centersAux_append,List.reverse_append,List.map_append]
  rcases hend with ⟨hz,hcont,hcov⟩ | ⟨_,rfl⟩
  · obtain ⟨fs,ho,he',hf'⟩ := hK y x hcont
    refine ⟨f::fs,⟨.inl hz,?_,ho⟩,?_,?_⟩
    · intro w hw hp
      obtain ⟨v,hv,rfl⟩ := mem_map.mp (hf' w hw)
      have hy := (mem_filter.mp hv).2
      exact hcov v (query_of_pop Jt src θ t ρ st J (fun e he => hy e (hs.mono he)) hp) hy
    · rw [he',he,List.append_assoc]; rfl
    · intro w hw
      rcases List.mem_append.mp (show w ∈ f.cs ++ collect fs from hw) with h | h
      · exact hf w h
      · exact free_mono hs.mono (hf' w h)
  · exact ⟨[f],⟨.inr rfl,by simp [collect],trivial⟩,
      by simpa only [collect,List.flatMap_cons,List.flatMap_nil,List.append_nil] using he,
      by simpa only [collect,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hf⟩

private lemma found (st : LocalS) : ∀ (fam : List LocalT) (i : ℕ) (r : ℕ × LocalT),
    candidate Eset U st fam i = some r → r.2 ∈ fam
  | [], _, _, h => by simp [candidate] at h
  | J :: js, i, r, h => by
    rw [candidate] at h
    split at h
    · rw [← Option.some.inj h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (found st js (i+1) r h)

set_option maxHeartbeats 1200000 in
theorem trace_tree (fam : List LocalT) (query : LocalS → LocalT → List (Vtx (n+b) n))
    (sat : LocalS → List (Vtx (n+b) n))
    (hlen : ∀ st J, J ∈ fam → query st J = classQueryMS Jt src θ t ρ st J ∧
      (query st J).length ≤ 100*t) :
    ∀ fuel, Continues Jt θ t ρ (treeSt Eset U k fam query sat fuel)
  | 0 => by
    intro st x hx; simp [treeSt] at hx; subst x; exact Trace.refl _
  | fuel + 1 => by
    intro st x hx
    simp only [treeSt] at hx
    refine continues_sat Eset (K := _) ?_ (sat st) st x hx
    apply continues_end
    intro s z hz
    cases hc : candidate Eset U s fam 0 with
    | none =>
      simp only [hc,List.mem_singleton] at hz
      subst z; exact Trace.refl _
    | some pair =>
      obtain ⟨i,J⟩ := pair
      simp only [hc] at hz
      refine (continues_commit (K := _) ?_ (covering Eset J).toList _ z hz).skip Subset.rfl rfl
      apply continues_end
      intro u y hy
      obtain ⟨heq,hl⟩ := hlen u J (found Eset U s fam _ _ hc)
      dsimp only at hy
      rw [heq] at hy hl
      apply trace_class Eset src _ J hl hy
      apply continues_end
      apply continues_test
      apply continues_end
      intro v q hq
      dsimp only at hq
      split at hq
      · rw [List.mem_singleton] at hq; subst q; exact Trace.refl _
      · exact (trace_tree fam query sat hlen fuel _ q hq).skip Subset.rfl rfl

/-- The exact chronological list of original center labels for the
chosen witness, with no additional choice of witness by the encoder. -/
theorem trace_supWit (ks k D : ℕ) (F : Rs → List LocalT)
    (query : Rs → LocalS → LocalT → List (Vtx (n+b) n))
    (sat : Rs → LocalS → List (Vtx (n+b) n)) (x : Σ _ : Rs, LocalE)
    (hlen : ∀ st J, J ∈ F x.1 → query x.1 st J = classQueryMS Jt src θ t x.1 st J ∧
      (query x.1 st J).length ≤ 100*t) :
    ∃ fs : List Frm, Ordered fs ∧
      (centersAux (supWit ks k D F query sat x).log).reverse.map
        x.1.vertex = collect fs := by
  rw [supWit]
  split_ifs with h
  · have hw := (Classical.choose_spec (exists_cut_of_mem h)).2.1
    obtain ⟨fs,ho,he,_⟩ := trace_tree _ _ _ src _ _ _ hlen _ _ _ hw
    exact ⟨fs,ho,he⟩
  · exact ⟨[],trivial,rfl⟩

end ClassFrame
end TheoremP.Mobius.Stage
