module

public import TheoremP.D9SatSweep
public import TheoremP.D9SlotPull

@[expose] public section

/-!
# A single saturation policy for all the odd families

An original diffuse graph need not be determined by its residual graph.
This file uses the unconstrained entries of a term's allowed-edge function,
at vertices outside its dense set, to carry that information into the
restricted tree. These entries are never inspected by the activation
test or the dense-star product. In particular this does not change the
decoder's alphabet. The same tag is retained by the diffuse singleton.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n b : ℕ}
local notation "Source" => Finset (E (m+b) m)
local notation "Target" => Finset (E (n+b) n)
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "LocalT" => Term (n+b) n
local notation "FullT" => Term (m+b) m

/-- Only the finite set of masks used in the circuit needs a code.
The empty mask is reserved for padding in the odd-family enumeration. -/
structure MaskCode (m n b : ℕ) where
  masks : Finset (Finset (E (m+b) m))
  zero : ∅ ∈ masks
  write : Finset (E (m+b) m) → Finset (E (n+b) n)
  write_zero : write ∅ = ∅
  inj : Set.InjOn write ↑masks

theorem maskCode_exists {r : ℕ} (S : Finset Source) (hS : S.card ≤ 2^r)
    (hn : r < n) : ∃ c : MaskCode m n b, c.masks = insert ∅ S := by
  let D := insert (∅ : Source) S
  have h0 : ∅ ∈ D := mem_insert_self _ _
  have hcap : Fintype.card D ≤ Fintype.card Target := by
    rw [Fintype.card_coe, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : D.card ≤ 2^r + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right hS _)
    refine h1.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < 2)
      (show r+1 ≤ (n+b)*n by exact hn.trans_le (Nat.le_mul_of_pos_left n (by omega)))))
    rw [pow_succ]
    have : 0 < 2^r := by positivity
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcap
  let τ := Equiv.swap (f ⟨∅, h0⟩) ∅
  let write : Source → Target := fun x => if h : x ∈ D then τ (f ⟨x,h⟩) else ∅
  refine ⟨⟨D,h0,write,?_,?_⟩,rfl⟩
  · simp [write, h0, τ]
  · intro x hx y hy e
    simp only [write, dite_eq_left (show x ∈ D from hx), dite_eq_left (show y ∈ D from hy)] at e
    exact congrArg Subtype.val (f.injective (τ.injective e))

variable (c : MaskCode m n b)

/-- Every location outside a small exception set carries the same value.
The definition does not use the term's current dense set. -/
def MaskCode.Carries (J : LocalT) (X : Source) : Prop :=
  X ∈ c.masks ∧ ∃ B : Finset (Vtx (n+b) n), B.card < n ∧ ∀ w ∉ B, J.A w = c.write X

theorem MaskCode.unique {J : LocalT} {X Y : Source}
    (hX : c.Carries J X) (hY : c.Carries J Y) : X = Y := by
  obtain ⟨hx,B,hB,h₁⟩ := hX
  obtain ⟨hy,D,hD,h₂⟩ := hY
  obtain ⟨w,hw⟩ : ∃ w : Vtx (n+b) n, w ∉ B ∪ D := by
    by_contra! h
    have hle := (card_le_card (show univ ⊆ B ∪ D from fun w _ => h w)).trans (card_union_le B D)
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  exact c.inj hx hy ((h₁ w (fun h => hw (mem_union_left _ h))).symm.trans
    (h₂ w (fun h => hw (mem_union_right _ h))))

def MaskCode.read (J : LocalT) : Source :=
  if h : ∃ X, c.Carries J X then Classical.choose h else ∅

theorem MaskCode.read_eq {J : LocalT} {X : Source} (h : c.Carries J X) :
    c.read J = X := by
  have hex : ∃ Y, c.Carries J Y := ⟨X,h⟩
  rw [MaskCode.read, dite_eq_left hex]
  exact c.unique (Classical.choose_spec hex) h

/-- Attach the code *before* odd-family enumeration. This ensures that the
diffuse singleton retains the same allowed sets as its parent term. -/
def MaskCode.mark (ρ : Rs) (J : FullT) : FullT :=
  {J with A := fun w => if w ∈ J.H then J.A w else (c.write J.C).map ρ.edge}

theorem MaskCode.mark_alive (ρ : Rs) (J : FullT) :
    Alive ρ (c.mark ρ J) ↔ Alive ρ J := by
  unfold Alive
  apply and_congr_left
  intro _
  exact forall_congr' (fun w => forall_congr' fun hw => by simp only [mark, ite_eq_left (show w ∈ J.H from hw)])

theorem MaskCode.mark_pull (ρ : Rs) (J : FullT) :
    Term.pull ρ (c.mark ρ J) = {Term.pull ρ J with A := fun w =>
      if w ∈ (Term.pull ρ J).H then (Term.pull ρ J).A w else c.write J.C} := by
  have hm : ∀ X : Target, ρ.residual (X.map ρ.edge) = X := by
    intro X; ext e; simp [Restriction.residual]
  refine congrArg (fun A => (⟨(Term.pull ρ J).H, A, (Term.pull ρ J).C⟩ : LocalT)) ?_
  funext w
  simp only [mem_pullH]
  by_cases hw : ρ.vertex w ∈ J.H <;> simp [Term.pull, mark, hw, hm]

theorem MaskCode.carries_mark (ρ : Rs) (J : FullT) (hX : J.C ∈ c.masks)
    (hh : (Term.pull ρ J).H.card < n) : c.Carries (Term.pull ρ (c.mark ρ J)) J.C := by
  rw [c.mark_pull]
  exact ⟨hX, _, hh, fun w hw => ite_eq_right hw⟩

/-- Changing only the unused entries is invisible to the full-board
decoder, including its check on already exposed zero bits. -/
theorem MaskCode.mark_pass (ρ : Rs) (J : FullT) (Eset U P seg : Target) :
    passEFull ρ Eset U P seg (c.mark ρ J) ↔ passEFull ρ Eset U P seg J := by
  simp (config := {contextual := true}) only [passEFull, Deferred.DenseOK, mark, ite_true]

/-- In particular, the same mask is readable for the diffuse-only kind,
which has forgotten which locations used to be dense. -/
lemma MaskCode.mark_odd (ρ : Rs) (N a : ℕ) (Lb : List FullT) (hn : 0 < n)
    (hL : ∀ J ∈ Lb, J.C ∈ c.masks ∧ (Term.pull ρ J).H.card < n) :
    ∀ J ∈ Leaves.oddFN N (Lb.map (c.mark ρ)) a, c.read (Term.pull ρ J) = J.C := by
  let P : FullT → Prop := fun J => c.Carries (Term.pull ρ J) J.C
  have hp : ∀ J ∈ Lb.map (c.mark ρ), P J := by
    intro J hJ
    obtain ⟨L,hL',rfl⟩ := List.mem_map.1 hJ
    exact c.carries_mark ρ L (hL L hL').1 (hL L hL').2
  have hn0 : P Leaves.termNil := by
    refine ⟨c.zero, ∅, by simpa using hn, fun w _ => ?_⟩
    change ρ.residual (∅ : Source) = c.write ∅
    rw [c.write_zero, residual_empty]
  have hg : ∀ j, P ((Lb.map (c.mark ρ)).getD j Leaves.termNil) := by
    intro j
    rcases getD_mem_or (Lb.map (c.mark ρ)) j Leaves.termNil with h | h
    · exact hp _ h
    · rw [h]; exact hn0
  intro J hJ
  apply c.read_eq
  unfold Leaves.oddFN at hJ
  split_ifs at hJ
  · exact hp J (List.mem_of_mem_take hJ)
  unfold Leaves.oddKind at hJ
  split_ifs at hJ
  · rw [List.mem_singleton] at hJ; subst J; exact hg _
  · rcases List.mem_append.1 hJ with h | h
    · exact hp J (List.mem_of_mem_take h)
    · rw [List.mem_singleton] at h; subst J; exact hg _
  · rcases List.mem_append.1 hJ with h | h
    · exact hp J h
    · rw [List.mem_singleton] at h; subst J; exact hg _
  · rw [List.mem_singleton] at hJ; subst J
    exact hg _
  · simp at hJ

section Congr
variable {a d : ℕ} (fam : List (Term a d))
local notation "St" => State a d

/-- The actual list and its reconstruction from the log. The two lists
agree exactly when the saturation function is inspected. In the middle
of an ordinary stage the reconstruction is ahead by the current term. -/
private def frame (s : St) := (s.processed, stageOrig fam s.log)

variable {K K' : State a d → StList a d} (Eset U : Finset (E a d)) (k : ℕ)

private lemma eq_commit : ∀ es s, (∀ z, frame fam z = frame fam s → K z = K' z) →
    commitSt es s K = commitSt es s K'
  | [], s, h => h s rfl
  | e :: es, s, h => by
    simp only [commitSt]
    split <;> exact eq_commit es _ h

private lemma eq_end (s : St) (h : ∀ z, frame fam z = frame fam s → K z = K' z) :
    endBlockSt k K s = endBlockSt k K' s := by
  simp only [endBlockSt]
  split <;> first | rfl | exact congrArg (s :: ·) (h _ rfl)

private lemma eq_star (sat : Bool) :
    ∀ ws s, (∀ z, frame fam z = frame fam s → K z = K' z) →
    starBlockSt Eset sat ws s K = starBlockSt Eset sat ws s K'
  | [], s, h => h s rfl
  | w :: ws, s, h => by
    simp only [starBlockSt]
    split
    · apply List.flatMap_congr
      intro f _
      split_ifs <;> first | rfl | exact eq_star sat ws _ h
    · exact eq_star sat ws _ h

private lemma eq_test :
    ∀ es s, (∀ z, frame fam z = frame fam s → K z = K' z) →
    testBlockSt Eset k es s K = testBlockSt Eset k es s K'
  | [], s, h => h s rfl
  | e :: es, s, h => by
    simp only [testBlockSt]
    split_ifs <;> first
      | rfl
      | exact eq_test es _ h
      | exact congrArg (_ :: ·) (eq_test es _ h)
      | exact congrArg₂ List.append (congrArg (_ :: ·) (eq_test es _ h)) rfl
      | exact congrArg₂ List.append rfl (congrArg (_ :: ·) (eq_test es _ h))
      | exact congrArg₂ List.append (congrArg (_ :: ·) (eq_test es _ h))
          (congrArg (_ :: ·) (eq_test es _ h))

private lemma candidate_index_at (s : St) :
    ∀ (us : List (Term a d)) (q i : ℕ) (J : Term a d),
    candidate Eset U s us q = some (i,J) → ∃ j, i = q + j ∧ us[j]? = some J
  | [], _, _, _, h => by simp [candidate] at h
  | x :: xs, q, i, J, h => by
    simp only [candidate] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0,rfl,rfl⟩
    · obtain ⟨j,rfl,hj⟩ := candidate_index_at s xs _ i J h
      exact ⟨j+1, by omega, hj⟩

/-- Agreement is needed only at stage boundaries. In particular no
assumption about nonexistent source lists of arbitrary states is used. -/
theorem treeSt_sat_congr (query : St → Term a d → List (Vtx a d))
    (sat sat' : St → List (Vtx a d))
    (hag : ∀ s : St, s.processed = stageOrig fam s.log → sat s = sat' s) :
    ∀ fuel s, s.processed = stageOrig fam s.log →
    treeSt Eset U k fam query sat fuel s = treeSt Eset U k fam query sat' fuel s
  | 0, _, _ => rfl
  | fuel+1, s, hs => by
    simp only [treeSt, hag s hs]
    apply eq_star fam
    intro z hz
    apply eq_end fam
    intro u hu
    have hu' := hu.trans hz
    have he : u.processed = stageOrig fam u.log :=
      (congrArg Prod.fst hu').trans (hs.trans (congrArg Prod.snd hu').symm)
    cases hc : candidate Eset U u fam 0 with
    | none => rfl
    | some ij =>
      obtain ⟨i,J⟩ := ij
      obtain ⟨j, hj, heJ⟩ := candidate_index_at Eset U u fam _ _ _ hc
      rw [zero_add] at hj
      subst j
      apply eq_commit fam
      intro s₁ h₁
      apply eq_end fam
      intro s₂ h₂
      apply eq_star fam
      intro s₃ h₃
      apply eq_end fam
      intro s₄ h₄
      apply eq_test fam
      intro s₅ h₅
      apply eq_end fam
      intro s₆ h₆
      have hst := h₆.trans (h₅.trans (h₄.trans (h₃.trans (h₂.trans h₁))))
      have hproc : s₆.processed = u.processed := congrArg Prod.fst hst
      have hlog : stageOrig fam s₆.log = stageOrig fam (.stage i :: u.log) := congrArg Prod.snd hst
      split
      · rfl
      · apply treeSt_sat_congr query sat sat' hag fuel
        change J :: s₆.processed = stageOrig fam s₆.log
        simp only [hproc, he, hlog, stageOrig, heJ]

end Congr
/-- Decode just the diffuse set. No dense data are needed for saturation. -/
def MaskCode.restore (J : LocalT) : FullT := ⟨∅,fun _ => ∅,c.read J⟩

/-- A *single* function for all families. Both the family identifier and
the term indices are absent from its arguments. -/
def MaskCode.policy (k : ℕ) (ρ : Rs) (s : State (n+b) n) : List (Vtx (n+b) n) :=
  satSweep ρ (s.processed.map c.restore) k s

theorem MaskCode.policy_length (k : ℕ) (ρ : Rs) (s : State (n+b) n) :
    (c.policy k ρ s).length ≤ 2*k := satSweep_length _ _ _ _

private theorem unionC_restore (ρ : Rs) (xs : List FullT)
    (hx : ∀ J ∈ xs, c.read (Term.pull ρ J) = J.C) :
    ∀ l : List (Step (n+b) n),
    unionC ((stageOrig (xs.map (Term.pull ρ)) l).map c.restore) = unionC (stageOrig xs l)
  | [] => rfl
  | a :: l => by
    have ih := unionC_restore ρ xs hx l
    cases a with
    | stage i =>
      cases he : xs[i]? with
      | none => simpa only [stageOrig, List.getElem?_map, he, Option.map_none] using ih
      | some J =>
        have hJ := hx J (List.mem_of_getElem? he)
        simp only [stageOrig, List.getElem?_map, he, Option.map_some, List.map_cons]
        change c.read (Term.pull ρ J) ∪ _ = J.C ∪ _
        rw [hJ]; exact congrArg (J.C ∪ ·) ih
    | _ => exact ih

/-- The global policy agrees with the sweep on all reached calls.
Nothing is demanded of the policy at states with a spurious history. -/
theorem MaskCode.tree_eq (k fuel : ℕ) (ρ : Rs) (xs : List FullT)
    (hx : ∀ J ∈ xs, c.read (Term.pull ρ J) = J.C) (Eset U : Target)
    (query : State (n+b) n → LocalT → List (Vtx (n+b) n)) :
    treeSt Eset U k (xs.map (Term.pull ρ)) query (c.policy k ρ) fuel ⟨∅,∅,0,[],[]⟩ =
    treeSt Eset U k (xs.map (Term.pull ρ)) query (sweepPolicy ρ xs k) fuel ⟨∅,∅,0,[],[]⟩ := by
  refine treeSt_sat_congr _ _ _ _ _ _ _ ?_ _ _ rfl
  intro s hs
  have hC : unionC (s.processed.map c.restore) = unionC (stageOrig xs s.log) := by
    rw [hs]; exact unionC_restore c ρ xs hx s.log
  unfold policy sweepPolicy satSweep satOrder
  have he : satOrigSet ρ (s.processed.map c.restore) s.P =
      satOrigSet ρ (stageOrig xs s.log) s.P := by
    apply Finset.filter_congr; intro w _
    unfold SatOrig origDeg; rw [hC]
  rw [he]

/-- All the logged saturation checks at a support witness under the one
common policy. Only recovery at the restriction of interest is required. -/
theorem MaskCode.supWit_checked (ks k D : ℕ) (F : Rs → List LocalT)
    (query : Rs → State (n+b) n → LocalT → List (Vtx (n+b) n))
    (x : Σ _ : Rs, Target) (xs : List FullT) (hF : F x.1 = xs.map (Term.pull x.1))
    (hx : ∀ J ∈ xs, c.read (Term.pull x.1 J) = J.C) :
    SweepLog x.1 xs (supWit ks k D F query (c.policy k) x).log := by
  rw [supWit]
  split_ifs with h
  · have hc := (Classical.choose_spec (exists_cut_of_mem h)).2.1
    generalize Classical.choose (exists_cut_of_mem h) = z at hc ⊢
    rw [hF, c.tree_eq _ _ _ _ hx] at hc
    have h0 : SweepOK x.1 xs (⟨∅,∅,0,[],[]⟩ : State (n+b) n) :=
      ⟨rfl, fun _ _ _ he => by simp at he⟩
    exact (sweep_treeSt _ _ _ _ _ _ _ _ _ h0 _ hc).2
  · exact fun _ _ _ he => by simp at he

/-- The family input to the simultaneous counting and window theorem.
The unmarked list is fixed before the second restriction. -/
def MaskCode.family {ι : Type} (r : ℕ) (Lb : ι → List FullT) (i : ι × Fin (5 * 2^r + 2))
    (ρ : Rs) : List LocalT :=
  stageFamL r (fun j => (Lb j).map (c.mark ρ)) ρ i

theorem MaskCode.hlink {ι : Type} (r : ℕ) (Lb : ι → List FullT)
    (hN : ∀ j, (Lb j).length ≤ 2^r) (j : ι) (ρ : Rs) (fam : List LocalT)
    (h : Leaves.OddFamL (aliveFamily ρ ((Lb j).map (c.mark ρ))) fam) :
    ∃ a, c.family r Lb (j,a) ρ = fam :=
  stage_hlinkL r (fun j => (Lb j).map (c.mark ρ)) (fun i => by simpa using hN i) j ρ fam h

/-- The original list at one slot, with the same filtering of the dead
terms as the tree. -/
def MaskCode.originals {ι : Type} (r : ℕ) (Lb : ι → List FullT)
    (i : ι × Fin (5 * 2^r + 2)) (ρ : Rs) : List FullT :=
  (Leaves.oddFN (2^r) ((Lb i.1).map (c.mark ρ)) i.2).filter fun J => decide (Alive ρ J)

/-- The same encoder supplies the decoder invariants at *every* slot
of the `5·2^r+2` enumeration, including diffuse singletons and padding. -/
theorem MaskCode.supWit_family {ι : Type} (r ks k D : ℕ) (Lb : ι → List FullT)
    (hn : 0 < n) (hL : ∀ j, ∀ J ∈ Lb j, J.C ∈ c.masks ∧ J.H.card < n)
    (query : Rs → State (n+b) n → LocalT → List (Vtx (n+b) n))
    (i : ι × Fin (5 * 2^r + 2)) (x : Σ _ : Rs, Target) :
    SweepLog x.1 (c.originals r Lb i x.1)
      (supWit ks k D (c.family r Lb i) query (c.policy k) x).log := by
  refine c.supWit_checked _ _ _ _ _ _ _ rfl ?_
  intro J hJ
  exact c.mark_odd x.1 (2^r) i.2 (Lb i.1) hn (fun L h =>
    ⟨(hL i.1 L h).1, (x.1.heavy_le L.H).trans_lt (hL i.1 L h).2⟩) J (List.mem_filter.1 hJ).1

end TheoremP.Mobius.Stage
