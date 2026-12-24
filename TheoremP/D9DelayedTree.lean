module

public import TheoremP.D9Delayed
public import TheoremP.D9SupportFam

@[expose] public section

/-!
# Free-edge bounds after a class block imply the delayed cap at every witness

A stage may provisionally exceed the cap. No saturation can occur during
the commitment or class block. Every continuing branch of the class block
has occupied all queried vertices. It suffices to bound the edges avoiding
those vertices on the free board when the class list is chosen.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n b : ℕ}

/-- The local condition on the class policy at the moment it is called.
It concerns only edges left after deleting its queried vertices. -/
def ClassRemainder (fam : List (Term m n)) (A : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) : Prop :=
  ∀ st, ∀ J ∈ fam, (J.C.filter fun e =>
    freeE st.P e ∧ Sum.inl e.1 ∉ query st J ∧ Sum.inr e.2 ∉ query st J).card ≤ A

namespace Charge
variable {fam : List (Term m n)} {A : ℕ} {mask : ℕ → Prop} {st : State m n}

/-- Entries whose mask is true are required to satisfy the cap now.
A single index may be masked out until the current class block completes. -/
structure Safe (fam : List (Term m n)) (A : ℕ) (mask : ℕ → Prop) (st : State m n) : Prop where
  late : DelayedCap fam A st.log.reverse
  read : prefP st.log.reverse = st.P
  now : ∀ j, Step.stage j ∈ st.log → mask j →
    ((stepX fam (.stage j)).filter (freeE st.P)).card ≤ A

private def bump (P : Finset (E m n)) (s : Step m n) : Finset (E m n) :=
  match stepP s with
  | some e => insert e P
  | none => P

private lemma Safe.next (h : Safe fam A mask st) (s : Step m n)
    (hs : isSatStep s = true → ∀ j, mask j)
    (ha : ∀ j, s = .stage j → ¬mask j) (B : Finset (E m n)) :
    Safe fam A mask { st with P := bump st.P s, B := B, log := s :: st.log } := by
  constructor
  · change DelayedCap fam A (s :: st.log).reverse
    rw [List.reverse_cons]
    intro pre w e suf he j hj
    cases suf using List.reverseRecOn with
    | nil =>
      have hq : pre = st.log.reverse ∧ Step.sat w e = s := by simpa using he
      obtain ⟨rfl, rfl⟩ := hq
      rw [h.read]
      exact h.now j (by simpa using hj) (hs rfl j)
    | append_singleton l x =>
      have hq : (pre ++ Step.sat w e :: l) ++ [x] = st.log.reverse ++ [s] := by
        simpa only [List.append_assoc, List.cons_append] using he
      exact h.late pre w e l (List.append_inj_left' hq rfl) j hj
  · change prefP (s :: st.log).reverse = bump st.P s
    rw [List.reverse_cons, ← h.read]
    cases he : stepP s with
    | none => simp [bump, prefP, List.filterMap_append, he]
    | some e => ext; simp [bump, prefP, List.filterMap_append, he]
  · intro j hj hm
    have hsub : st.P ⊆ bump st.P s := by
      unfold bump; split <;> simp
    rcases List.mem_cons.mp hj with hj | hj
    · exact (ha j hj.symm hm).elim
    refine le_trans (card_le_card ?_) (h.now j hj hm)
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, freeE_mono hsub (mem_filter.mp he).2⟩

private lemma Safe.cut (h : Safe fam A mask st) :
    Safe fam A mask {st with log := .cut st.P st.B :: st.log} :=
  h.next (.cut st.P st.B) (by simp [isSatStep]) (by simp) _

private lemma Safe.mark (h : Safe fam A (fun _ => True) st) (i : ℕ) :
    Safe fam A (fun j => j ≠ i) { st with log := .stage i :: st.log } := by
  have hn : Safe fam A (fun j => j ≠ i) st :=
    ⟨h.late, h.read, fun j hj _ => h.now j hj trivial⟩
  exact hn.next (.stage i) (by simp [isSatStep]) (by simp [eq_comm]) _

private lemma candidate_get (Eset U : Finset (E m n)) (st : State m n) :
    ∀ (L : List (Term m n)) (k i : ℕ) (J : Term m n),
      candidate Eset U st L k = some (i, J) → k ≤ i ∧ L[i-k]? = some J
  | [], _, _, _, h => by simp [candidate] at h
  | J :: Js, k, i, K, h => by
    rw [candidate] at h
    split_ifs at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    · obtain ⟨hi,hj⟩ := candidate_get Eset U st Js (k+1) i K h
      refine ⟨by omega, ?_⟩
      rw [show i-k = i-(k+1)+1 by omega]
      simpa using hj

private lemma Safe.resume (i : ℕ) (J : Term m n) (hj : fam[i]? = some J)
    (h : Safe fam A (fun j => j ≠ i) st) (hC : (J.C.filter (freeE st.P)).card ≤ A) :
    Safe fam A (fun _ => True) st := by
  refine ⟨h.late,h.read,?_⟩
  intro j he _
  by_cases hji : j = i
  · subst j; simpa [stepX, hj] using hC
  exact h.now j he hji


private def Good (fam : List (Term m n)) (A : ℕ) (s : State m n) : Prop :=
  DelayedCap fam A s.log.reverse

private lemma safeCommit {K : State m n → StList m n} :
    ∀ es st, Safe fam A mask st →
      (∀ s, Safe fam A mask s → ∀ x ∈ K s, Good fam A x) →
      ∀ x ∈ commitSt es st K, Good fam A x
  | [], st, h, hK => hK st h
  | e :: es, st, h, hK => by
    simp only [commitSt]
    split_ifs
    · exact safeCommit es st h hK
    · exact safeCommit es _ (h.next (.commit e) (by simp [isSatStep]) (by simp) st.B) hK

private lemma safeEnd (k : ℕ) {K : State m n → StList m n} (h : Safe fam A mask st)
    (hK : ∀ s, Safe fam A mask s → ∀ x ∈ K s, Good fam A x) :
    ∀ x ∈ endBlockSt k K st, Good fam A x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h.late
  split_ifs at hx
  · simp at hx
  · exact hK _ h.cut _ hx

private lemma safeStars (Eset : Finset (E m n)) (isSat : Bool)
    (hallow : isSat = true → ∀ j, mask j) {K : State m n → StList m n} :
    ∀ ws st, Safe fam A mask st →
      (∀ s, Safe fam A mask s → st.P ⊆ s.P → (∀ w ∈ ws, ¬ FreeV s.P w) →
        ∀ x ∈ K s, Good fam A x) →
      ∀ x ∈ starBlockSt Eset isSat ws st K, Good fam A x
  | [], st, h, hK => hK st h Subset.rfl (by simp)
  | w :: ws, st, h, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      have hg : Safe fam A mask ⟨insert e st.P, st.B, st.stage, st.processed,
          (if isSat then Step.sat w e else Step.star w e) :: st.log⟩ := by
        cases isSat
        · exact h.next (.star w e) (by simp [isSatStep]) (by simp) _
        · exact h.next (.sat w e) (fun _ => hallow rfl) (by simp) _
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hx
          exact hx ▸ hg.late
        · simp only [ite_eq_left h1, ite_eq_right h2] at hx
          refine safeStars Eset isSat hallow ws _ hg ?_ x hx
          intro y hy hsub hrest
          refine hK y hy ((subset_insert e st.P).trans hsub) ?_
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact fun hf => hf e (hsub (mem_insert_self _ _)) h1.1
          · exact hrest _ hv
      · simp [ite_eq_right h1] at hx
    · simp only [starBlockSt, ite_eq_right hw]
      refine safeStars Eset isSat hallow ws _ h ?_
      intro y hy hsub hrest
      refine hK y hy hsub ?_
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fun hf => hw (fun e he => hf e (hsub he))
      · exact hrest _ hv

private lemma safeTests (Eset : Finset (E m n)) (k : ℕ) {K : State m n → StList m n} :
    ∀ es st, Safe fam A mask st →
      (∀ s, Safe fam A mask s → ∀ x ∈ K s, Good fam A x) →
      ∀ x ∈ testBlockSt Eset k es st K, Good fam A x
  | [], st, h, hK => hK st h
  | e :: es, st, h, hK => by
    have hnext : ∀ s, Safe fam A mask s →
        ∀ x ∈ (s :: (if k ≤ s.P.card then [] else
          testBlockSt Eset k es { s with log := .cut s.P s.B :: s.log } K)), Good fam A x := by
      intro s hs x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.late
      split_ifs at hx
      · simp at hx
      · exact safeTests Eset k es _ hs.cut hK x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact safeTests Eset k es st h hK
    rw [ite_eq_right c1]
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]
      exact hnext _ (h.next (.force e) (by simp [isSatStep]) (by simp) st.B)
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]
      exact hnext _ (h.next (.absent e) (by simp [isSatStep]) (by simp) (insert e st.B))
    rw [ite_eq_right c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (h.next (.absent e) (by simp [isSatStep]) (by simp) (insert e st.B)) x hx
    · exact hnext _ (h.next (.present e) (by simp [isSatStep]) (by simp) st.B) x hx


private lemma safeTree (Eset U : Finset (E m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (hc : ClassRemainder fam A query) :
    ∀ fuel st, Safe fam A (fun _ => True) st →
      ∀ x ∈ treeSt Eset U k fam query sat fuel st, Good fam A x
  | 0, st, h => by intro x hx; simp [treeSt] at hx; subst hx; exact h.late
  | fuel+1, st0, h => by
    simp only [treeSt]
    refine safeStars Eset true (by simp) _ _ h ?_
    intro sA hA _ _
    refine safeEnd k hA ?_
    intro st hst x hx
    revert hx
    cases hcan : candidate Eset U st fam 0 with
    | none => intro hx; simp at hx; subst hx; exact hst.late
    | some q =>
      obtain ⟨i,J⟩ := q
      have hj : fam[i]? = some J := by simpa using (candidate_get Eset U st fam 0 i J hcan).2
      intro hx
      try dsimp only at hx
      refine safeCommit _ _ (hst.mark i) ?_ x hx
      intro s h1
      refine safeEnd k h1 ?_
      intro s1 g1
      refine safeStars Eset false (by simp) _ _ g1 ?_
      intro s2 g2 hp hocc
      have hnew : (J.C.filter (freeE s2.P)).card ≤ A := by
        refine le_trans (card_le_card ?_) (hc s1 J (List.mem_of_getElem? hj))
        intro e he
        obtain ⟨he, hf⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨he, freeE_mono hp hf, fun h => hocc _ h hf.1, fun h => hocc _ h hf.2⟩
      refine safeEnd k (Safe.resume i J hj g2 hnew) ?_
      intro s3 g3
      refine safeTests Eset k _ _ g3 ?_
      intro s4 g4
      refine safeEnd k g4 ?_
      intro s5 g5 y hy
      split_ifs at hy
      · simp at hy; subst hy; exact g5.late
      · exact safeTree Eset U k query sat hc fuel
          { s5 with stage := s5.stage + 1, processed := J :: s5.processed }
          ⟨g5.late, g5.read, g5.now⟩ y hy

end Charge

/-- Every observed prefix satisfies the delayed cap, even if the last class
block is interrupted. -/
theorem delayedCap_treeSt (Eset U : Finset (E m n)) (k : ℕ) (fam : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {A : ℕ} (hc : ClassRemainder fam A query) (fuel : ℕ) :
    ∀ x ∈ treeSt Eset U k fam query sat fuel ⟨∅, ∅, 0, [], []⟩, DelayedCap fam A x.log.reverse := by
  refine Charge.safeTree Eset U k query sat hc fuel _ ?_
  constructor
  · intro pre w e suf he; simp at he
  · simp [prefP]
  · simp

/-- The precise local substitute for the unqueried term-size assumption, on
the support witnesses used by the word counter. -/
theorem delayedCap_supWit {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (x : Σ _ : γ, Finset (E (n+b) n))
    {A : ℕ} (hc : ClassRemainder (fam x.1) A (query x.1)) :
    DelayedCap (fam x.1) A (supWit ks kt D fam query sat x).log.reverse := by
  unfold supWit
  split_ifs with h
  · have hcut := Classical.choose_spec (exists_cut_of_mem h)
    exact delayedCap_treeSt _ _ kt (fam x.1) (query x.1) (sat x.1) hc (kt+1) _ hcut.2.1
  · intro pre w e suf he; simp at he

end TheoremP.Mobius.Stage
