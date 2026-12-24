module

public import TheoremP.D9ClassTrace

@[expose] public section

/-!
# The actual stage and star positions of each class frame

The residual log keeps stage indices even when two pulled terms coincide.
The trace below retains these indices and the ordered center labels in a
single list. A terminal stage may stop at its commitment cut without a
class block. All preceding stages, including those with no star answers,
have an indexed frame controlled by the corresponding term of the family.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame.Source
open Finset Classical Matching Deferred

variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "LocalS" => State (n+b) n
local notation "LocalT" => Term (n+b) n
local notation "LocalE" => Finset (E (n+b) n)
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t

/-- Stage indices and original center labels, in chronological order. -/
def events (ρ : Rs) : List (Step (n+b) n) → List (ℕ ⊕ Orig)
  | [] => []
  | .stage i :: l => events ρ l ++ [.inl i]
  | .star v _ :: l => events ρ l ++ [.inr (ρ.vertex v)]
  | _ :: l => events ρ l

def announced (p : Option ℕ) : List (ℕ ⊕ Orig) :=
  match p with
  | none => []
  | some i => [.inl i]

/-- Unlike the full log, the control projection omits steps other than
stages and ordinary star answers. Its final marker may be unpaired. -/
inductive Aligned (lookup : LocalT → ι) (family : List LocalT) :
    List (ℕ ⊕ Orig) → List Frm → Prop
  | nil : Aligned lookup family [] []
  | cut (i : ℕ) : Aligned lookup family [.inl i] []
  | frame {i : ℕ} {J : LocalT} {f : Frm} {ds : List (ℕ ⊕ Orig)} {fs : List Frm}
      (found : family[i]? = some J) (source : lookup J = f.src)
      (rest : Aligned lookup family ds fs) :
      Aligned lookup family (.inl i :: (f.cs.map Sum.inr ++ ds)) (f::fs)

variable {ρ : Restriction (m+b) m (n+b) n} {st y x : State (n+b) n}
    {lookup : Term (n+b) n → ι} {family : List (Term (n+b) n)} {p : Option ℕ}

private lemma events_star (l : List (Step (n+b) n))
    (h : ∀ s ∈ l, ∃ v e, s = .star v e) (st : LocalS) (ρ : Rs) :
    events ρ (l ++ st.log) = events ρ st.log ++
      ((centersAux l).reverse.map ρ.vertex).map Sum.inr := by
  induction l with
  | nil => simp [centersAux]
  | cons s l ih =>
    obtain ⟨v,e,rfl⟩ := h s List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.cons_append,events,centersAux,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,ht,List.append_assoc]

/-- When p is some i, the stage marker has already been emitted, but
the commitment block or the class block is still under consideration. -/
def Trace (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (t : ℕ) (ρ : Rs)
    (lookup : LocalT → ι) (family : List LocalT) (p : Option ℕ)
    (st x : LocalS) : Prop :=
  ∃ fs : List (ClassFrame Jt θ t), ∃ ds : List (ℕ ⊕ Orig), Ordered fs ∧
    (centersAux x.log).reverse.map ρ.vertex =
      (centersAux st.log).reverse.map ρ.vertex ++ collect fs ∧
    (∀ w ∈ collect fs, w ∈ freeBoardO ρ st) ∧
    events ρ x.log = events ρ st.log ++ ds ∧
    Aligned lookup family (announced p ++ ds) fs

lemma Trace.refl (st : LocalS) : Trace Jt θ t ρ lookup family p st st := by
  refine ⟨[],[],trivial,by simp [collect],by simp [collect],by simp,?_⟩
  cases p with
  | none => exact .nil
  | some i => exact .cut i

private lemma free_mono (h : st.P ⊆ y.P) : freeBoardO ρ y ⊆ freeBoardO ρ st := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
  exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,fun e he => (mem_filter.mp hv).2 e (h he)⟩,rfl⟩

lemma Trace.skip (h : Trace Jt θ t ρ lookup family p y x) (hp : st.P ⊆ y.P)
    (he : centersAux y.log = centersAux st.log) (hev : events ρ y.log = events ρ st.log) :
    Trace Jt θ t ρ lookup family p st x := by
  obtain ⟨fs,ds,ho,hl,hf,hd,ha⟩ := h
  rw [he] at hl
  rw [hev] at hd
  exact ⟨fs,ds,ho,hl,fun w hw => free_mono hp (hf w hw),hd,ha⟩

lemma Trace.stage {i : ℕ}
    (h : Trace Jt θ t ρ lookup family (some i) {st with log := .stage i :: st.log} x) :
    Trace Jt θ t ρ lookup family none st x := by
  obtain ⟨fs,ds,ho,hl,hf,hd,ha⟩ := h
  refine ⟨fs,.inl i :: ds,ho,hl,hf,?_,ha⟩
  simpa only [events,List.append_assoc,List.singleton_append] using hd

def Continues (Jt : ι → Finset (E (m+b) m)) (θ : ℝ) (t : ℕ) (ρ : Rs)
    (lookup : LocalT → ι) (family : List LocalT) (p : Option ℕ)
    (K : LocalS → StList (n+b) n) :=
  ∀ st, ∀ x ∈ K st, Trace Jt θ t ρ lookup family p st x
variable {K : State (n+b) n → StList (n+b) n} (Eset U : Finset (E (n+b) n)) (k : ℕ)

lemma continues_commit (hK : Continues Jt θ t ρ lookup family p K) : ∀ es,
    Continues Jt θ t ρ lookup family p (fun st => commitSt es st K)
  | [] => hK
  | e :: es => by
    intro st x hx
    simp only [commitSt] at hx
    split at hx
    · exact continues_commit hK es st x hx
    · exact (continues_commit hK es _ x hx).skip (subset_insert _ _) rfl rfl

lemma continues_end (hK : Continues Jt θ t ρ lookup family p K) :
    Continues Jt θ t ρ lookup family p (endBlockSt k K) := by
  intro st x hx
  simp only [endBlockSt,List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Trace.refl _
  split at hx
  · cases hx
  · exact (hK _ x hx).skip Subset.rfl rfl rfl

lemma continues_sat (hK : Continues Jt θ t ρ lookup family p K) : ∀ ws,
    Continues Jt θ t ρ lookup family p (fun st => starBlockSt Eset true ws st K)
  | [] => hK
  | w :: ws => by
    intro st x hx
    simp only [starBlockSt] at hx
    split at hx
    · obtain ⟨e,_,hx⟩ := List.mem_flatMap.mp hx
      split_ifs at hx
      · rw [List.mem_singleton] at hx
        subst x
        exact (Trace.refl _).skip (subset_insert _ _) rfl rfl
      · exact (continues_sat hK ws _ x hx).skip (subset_insert _ _) rfl rfl
      · cases hx
    · exact continues_sat hK ws st x hx

lemma continues_test (hK : Continues Jt θ t ρ lookup family p K) : ∀ es,
    Continues Jt θ t ρ lookup family p (fun st => testBlockSt Eset k es st K)
  | [] => hK
  | e :: es => by
    intro st x hx
    have hnext := continues_end k (continues_test hK es)
    simp only [testBlockSt] at hx
    split at hx
    · exact continues_test hK es st x hx
    split at hx
    · exact (hnext {st with P := insert e st.P, log := .force e :: st.log} x hx).skip
        (subset_insert _ _) rfl rfl
    split at hx
    · exact (hnext {st with B := insert e st.B, log := .absent e :: st.log} x hx).skip
        Subset.rfl rfl rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact (hnext {st with B := insert e st.B, log := .absent e :: st.log} x hx).skip
        Subset.rfl rfl rfl
    · exact (hnext {st with P := insert e st.P, log := .present e :: st.log} x hx).skip
        (subset_insert _ _) rfl rfl

variable (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι)

set_option maxHeartbeats 1200000 in
lemma trace_class (hK : Continues Jt θ t ρ (src ρ) family none K) (J : LocalT)
    {i : ℕ} (hi : family[i]? = some J)
    (hlen : (classQueryMS Jt src θ t ρ st J).length ≤ 100*t)
    (hx : x ∈ starBlockSt Eset false (classQueryMS Jt src θ t ρ st J) st K) :
    Trace Jt θ t ρ (src ρ) family (some i) st x := by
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
  have hev : events ρ y.log = events ρ st.log ++ f.cs.map Sum.inr := by
    rw [hs.log]
    apply events_star l _ st ρ
    intro u hu
    obtain ⟨v,_,e,_,heq⟩ := hs.steps u hu
    exact ⟨v,e,heq⟩
  rcases hend with ⟨hz,hcont,hcov⟩ | ⟨_,rfl⟩
  · obtain ⟨fs,ds,ho,he',hf',hd,ha⟩ := hK y x hcont
    refine ⟨f::fs,f.cs.map Sum.inr ++ ds,⟨.inl hz,?_,ho⟩,?_,?_,?_,.frame hi rfl ha⟩
    · intro w hw hp
      obtain ⟨v,hv,rfl⟩ := mem_map.mp (hf' w hw)
      have hy := (mem_filter.mp hv).2
      exact hcov v (query_of_pop Jt src θ t ρ st J (fun e he => hy e (hs.mono he)) hp) hy
    · rw [he',he,List.append_assoc]; rfl
    · intro w hw
      rcases List.mem_append.mp (show w ∈ f.cs ++ collect fs from hw) with h | h
      · exact hf w h
      · exact free_mono hs.mono (hf' w h)
    · rw [hd,hev,List.append_assoc]
  · refine ⟨[f],f.cs.map Sum.inr,⟨.inr rfl,by simp [collect],trivial⟩,
      by simpa only [collect,List.flatMap_cons,List.flatMap_nil,List.append_nil] using he,
      by simpa only [collect,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hf,hev,?_⟩
    have hfinal : Aligned (src ρ) family [] ([] : List Frm) := .nil
    simpa only [announced,List.singleton_append,List.append_nil] using
      (Aligned.frame (f := f) hi rfl hfinal)

private lemma found (st : LocalS) : ∀ (fam : List LocalT) (i : ℕ) (r : ℕ × LocalT),
    candidate Eset U st fam i = some r → ∃ j, r.1 = i+j ∧ fam[j]? = some r.2
  | [], _, _, h => by simp [candidate] at h
  | J :: js, i, r, h => by
    rw [candidate] at h
    split at h
    · rw [← Option.some.inj h]; exact ⟨0,rfl,rfl⟩
    · obtain ⟨j,hj,hJ⟩ := found st js (i+1) r h
      exact ⟨j+1,by omega,hJ⟩

set_option maxHeartbeats 1200000 in
theorem trace_tree (fam : List LocalT) (query : LocalS → LocalT → List (Vtx (n+b) n))
    (sat : LocalS → List (Vtx (n+b) n))
    (hlen : ∀ st J, J ∈ fam → query st J = classQueryMS Jt src θ t ρ st J ∧
      (query st J).length ≤ 100*t) :
    ∀ fuel, Continues Jt θ t ρ (src ρ) fam none (treeSt Eset U k fam query sat fuel)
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
      obtain ⟨j,hj,hJ⟩ := found Eset U s fam _ _ hc
      change i = 0+j at hj
      rw [zero_add] at hj
      subst j
      apply Trace.stage (i := i)
      refine continues_commit (K := _) ?_ (covering Eset J).toList _ z hz
      apply continues_end
      intro u y hy
      obtain ⟨heq,hl⟩ := hlen u J (List.mem_of_getElem? hJ)
      dsimp only at hy
      rw [heq] at hy hl
      apply trace_class Eset src _ J hJ hl hy
      apply continues_end
      apply continues_test
      apply continues_end
      intro v q hq
      dsimp only at hq
      split at hq
      · rw [List.mem_singleton] at hq; subst q; exact Trace.refl _
      · exact (trace_tree fam query sat hlen fuel _ q hq).skip Subset.rfl rfl rfl

/-- The exact chronological list of original center labels for the
chosen witness, with no additional choice of witness by the encoder. -/
theorem trace_supWit (ks k D : ℕ) (F : Rs → List LocalT)
    (query : Rs → LocalS → LocalT → List (Vtx (n+b) n))
    (sat : Rs → LocalS → List (Vtx (n+b) n)) (x : Σ _ : Rs, LocalE)
    (hlen : ∀ st J, J ∈ F x.1 → query x.1 st J = classQueryMS Jt src θ t x.1 st J ∧
      (query x.1 st J).length ≤ 100*t) :
    ∃ fs : List Frm, Ordered fs ∧
      (centersAux (supWit ks k D F query sat x).log).reverse.map
        x.1.vertex = collect fs ∧
      Aligned (src x.1) (F x.1) (events x.1 (supWit ks k D F query sat x).log) fs := by
  rw [supWit]
  split_ifs with h
  · have hw := (Classical.choose_spec (exists_cut_of_mem h)).2.1
    obtain ⟨fs,ds,ho,he,_,hd,ha⟩ := trace_tree _ _ _ src _ _ _ hlen _ _ _ hw
    refine ⟨fs,ho,he,?_⟩
    change events x.1 _ = ds at hd
    rw [hd]
    exact ha
  · exact ⟨[],trivial,rfl,.nil⟩

end TheoremP.Mobius.Stage.ClassFrame.Source
