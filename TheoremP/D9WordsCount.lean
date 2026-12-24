module

public import TheoremP.D9H2TopX

@[expose] public section

/-!
# `hwords`: at most `(j+1)/256` exceptional edges (`256 e ≤ j + 1`)

Prior art checked (22 Dec, 23:45 UTC): `Deferred.words` (D9Words) keeps the tag patterns with
`256 · #(tag 2) ≤ j + 1`; `wordsX` (D9Enc) filters through `toWord`.  `hwords` is a named
hypothesis of `h2_top_famX`, `h2_top_regimeX`, `h2_top_window` and `d9_main`; no file on main
proves it or counts the saturation steps of a log.  The third seat keeps `hsat`; its files are
untouched.

The text: MixedSwitching (MS) at 31605cfd, `continuation/MixedSwitching.md`.
* l. 7: `c = 2^−12`.
* l. 44: the exclusion list `B*` gets the whole remaining free `G` after each block.
* l. 48: a saturated query "frees at least `n/16` exclusion edges, so the number of exceptional
  queries `e` is at most `16c(k+1)`".
* l. 87: "`j = a+b₀+e+u`. The saturation argument gives `e ≤ 16c(j+1)`: at most `cn` edges are
  added to the exclusion union per stage, while any saturated query removes `≥ n/16` … The sum
  of processed stages is at most `j+1`."  With `c = 2^−12`: `256 e ≤ j + 1`.
* l. 108: an exceptional answer's partner is recorded among `≤ 2n` labels (`N₂ = 2n`, tag 2).

Contents.
* `potential_count`: the potential argument on any list of steps.  If `Φ ≥ 0` starts at `0`,
  drops by `≥ δ` at each saturation step, rises by `≤ A` at each stage step and does not rise
  otherwise, then `Φ + δ · #sat ≤ A · #stage`.
* `sat_le_stage`: with `256 A ≤ δ` (`δ = n/16`, `A = cn = n/4096`) and `A > 0`,
  `256 · #sat ≤ #stage`.
* `tagTwo_le_sat`: if tag 2 is only given to saturation answers of the witness log, the word's
  tag-2 count is at most `#sat` (the tag-2 edges are distinct edges of `T`).
* `mkWordX_mem_wordsX`: from `256 · #sat ≤ j + 1`, the word is in `wordsX`.
* `hwords_of_potential`: `h2_top_famX`'s `hwords`, from the potential facts along every witness
  log (MS l. 44–48, 87), `#stage ≤ j + 1` (MS l. 87), and the tag-2 rule.
* `tagSat`: a `tagRest` that meets the tag-2 rule and `hrest` (2 on saturation answers, 3 else).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

variable {m n b : ℕ}

/-- Saturation answers of a log. -/
def satEdges {a c : ℕ} : List (Step a c) → List (E a c)
  | [] => []
  | .sat _ e :: l => e :: satEdges l
  | _ :: l => satEdges l

/-- Is a step a saturation answer. -/
def isSatStep {a c : ℕ} : Step a c → Bool
  | .sat _ _ => true
  | _ => false

/-- Is a step the start of an ordinary stage. -/
def isStageStep {a c : ℕ} : Step a c → Bool
  | .stage _ => true
  | _ => false

lemma satEdges_length {a c : ℕ} : ∀ l : List (Step a c), (satEdges l).length = l.countP isSatStep
  | [] => rfl
  | s :: l => by cases s <;> simp [satEdges, isSatStep, satEdges_length l, List.countP_cons]

/-- **The potential argument** (MS l. 87). -/
theorem potential_count {α : Type} (isD isA : α → Bool) (Φ : List α → ℕ) (δ A : ℕ)
    (L : List α) (h0 : Φ [] = 0)
    (hD : ∀ pre s suf, pre ++ s :: suf = L → isD s = true → Φ (pre ++ [s]) + δ ≤ Φ pre)
    (hA : ∀ pre s suf, pre ++ s :: suf = L → isA s = true → Φ (pre ++ [s]) ≤ Φ pre + A)
    (hO : ∀ pre s suf, pre ++ s :: suf = L → isD s = false → isA s = false →
      Φ (pre ++ [s]) ≤ Φ pre) :
    Φ L + δ * L.countP isD ≤ A * L.countP isA := by
  suffices H : ∀ pre suf, pre ++ suf = L → Φ pre + δ * pre.countP isD ≤ A * pre.countP isA by
    exact H L [] (List.append_nil L)
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _; simp [h0]
  | append_singleton pre s ih =>
    intro suf hs
    have hs' : pre ++ s :: suf = L := by rw [← hs]; simp
    have ih' := ih (s :: suf) hs'
    simp only [List.countP_append, List.countP_singleton]
    cases hd : isD s <;> cases ha : isA s
    · have := hO pre s suf hs' hd ha; simp; omega
    · have := hA pre s suf hs' ha; simp; nlinarith
    · have := hD pre s suf hs' hd; simp; nlinarith
    · have := hD pre s suf hs' hd; simp; nlinarith

/-- **`256 · #sat ≤ #stage`** (MS l. 48, 87 with `c = 2^−12`). -/
theorem sat_le_stage {a c : ℕ} (Φ : List (Step a c) → ℕ) (δ A : ℕ) (L : List (Step a c))
    (hA0 : 0 < A) (hδA : 256 * A ≤ δ) (h0 : Φ [] = 0)
    (hD : ∀ pre s suf, pre ++ s :: suf = L → isSatStep s = true → Φ (pre ++ [s]) + δ ≤ Φ pre)
    (hAs : ∀ pre s suf, pre ++ s :: suf = L → isStageStep s = true → Φ (pre ++ [s]) ≤ Φ pre + A)
    (hO : ∀ pre s suf, pre ++ s :: suf = L → isSatStep s = false → isStageStep s = false →
      Φ (pre ++ [s]) ≤ Φ pre) :
    256 * L.countP isSatStep ≤ L.countP isStageStep := by
  have h := potential_count isSatStep isStageStep Φ δ A L h0 hD hAs hO
  have h2 : A * (256 * L.countP isSatStep) ≤ A * L.countP isStageStep := by
    calc A * (256 * L.countP isSatStep) = 256 * A * L.countP isSatStep := by ring
      _ ≤ δ * L.countP isSatStep := Nat.mul_le_mul_right _ hδA
      _ ≤ A * L.countP isStageStep := by omega
  exact Nat.le_of_mul_le_mul_left h2 hA0

lemma orderOf_nodup {a c : ℕ} (log : List (Step a c)) (T : Finset (E a c))
    (hst : TreeStars log T) : (orderOf log T).Nodup := by
  refine List.nodup_append.mpr ⟨hst.1, nodup_toList _, ?_⟩
  intro e he f hf
  rw [mem_toList, mem_filter] at hf
  rintro rfl; exact hf.2 he

section
variable {γ : Type} (fam : γ → Finset (E (n+b) n) → List (Term (n+b) n))
    (wlog : γ → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : γ → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : γ → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

/-- **The tag-2 count is at most the number of saturation answers** (MS l. 87, 108). -/
theorem tagTwo_le_sat (y : Input γ (n+b) n (Vtx (n+b) n)) {j : ℕ}
    (hst : TreeStars (wlog y.1.1 y.1.2) y.1.2)
    (hj : ((TreeSide.ofLog fam wlog used bit tagRest).order y.1.1 y.1.2).length = j)
    (htag : ∀ e, (tagRest y.1.1 y.1.2 e).1 = 2 → e ∈ satEdges (wlog y.1.1 y.1.2)) :
    tagCount (tagAt (TreeSide.ofLog fam wlog used bit tagRest) y (j := j)) 2 ≤
      (wlog y.1.1 y.1.2).countP isSatStep := by
  rw [tagCount_tagAt _ y hj 2, ← satEdges_length]
  have hnd : (withTag (TreeSide.ofLog fam wlog used bit tagRest) y 2).Nodup :=
    (orderOf_nodup _ _ hst).filter _
  refine (hnd.subperm fun e he => ?_).length_le
  simp only [withTag, TreeSide.ofLog, TreeSide.ofCState, List.mem_filter] at he
  obtain ⟨-, he⟩ := he
  have he := of_decide_eq_true he
  unfold tagOf at he
  split_ifs at he with h
  · simp at he
  · exact htag e he

/-- **The word is in `wordsX`** once `256 · #sat ≤ j + 1`. -/
theorem mkWordX_mem_wordsX {j N₂ L Q : ℕ} (Wp : WordParamsX γ (n+b) n j N₂ L Q)
    (y : Input γ (n+b) n (Vtx (n+b) n))
    (hst : TreeStars (wlog y.1.1 y.1.2) y.1.2)
    (hj : ((TreeSide.ofLog fam wlog used bit tagRest).order y.1.1 y.1.2).length = j)
    (htag : ∀ e, (tagRest y.1.1 y.1.2 e).1 = 2 → e ∈ satEdges (wlog y.1.1 y.1.2))
    (hcount : 256 * (wlog y.1.1 y.1.2).countP isSatStep ≤ j + 1) :
    mkWordX (TreeSide.ofLog fam wlog used bit tagRest) Wp y ∈ wordsX j N₂ L Q := by
  have h := tagTwo_le_sat fam wlog used bit tagRest y hst hj htag
  simp only [wordsX, mem_filter, mem_univ, true_and, mkWordX_toWord, Deferred.words, mem_sigma]
  exact ⟨le_trans (Nat.mul_le_mul_left _ h) hcount, trivial⟩
end

/-- **A `tagRest` meeting the tag-2 rule**: 2 on the saturation answers of the log, 3 else. -/
def tagSat {a c : ℕ} (log : List (Step a c)) (e : E a c) : Fin 4 × Bool :=
  if e ∈ satEdges log then (2, false) else (3, false)

lemma tagSat_ne_zero {a c : ℕ} (log : List (Step a c)) (e : E a c) : (tagSat log e).1 ≠ 0 := by
  unfold tagSat; split_ifs <;> decide

lemma tagSat_two {a c : ℕ} (log : List (Step a c)) (e : E a c) (h : (tagSat log e).1 = 2) :
    e ∈ satEdges log := by
  unfold tagSat at h; split_ifs at h with h1
  · exact h1
  · exact absurd h (by decide)

/-- **`hwords` of `h2_top_famX`**, from the potential facts along every witness log (MS l. 44–48,
87: `Φ` = exclusion edges on the free board; a saturation answer drops it by `≥ δ = n/16`, a
stage start adds `≤ A = cn`), `#stage ≤ j + 1` (MS l. 87), and the tag-2 rule. -/
theorem hwords_of_potential {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (k ks D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (N₂ L Qw : ℕ)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (Wp : ι → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L Qw)
    (htag : ∀ i ρ T e, (tagRest i ρ T e).1 = 2 →
      e ∈ satEdges (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
    (Φ : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Step (n+b) n) → ℕ)
    (δ A : ℕ) (hA0 : 0 < A) (hδA : 256 * A ≤ δ)
    (h0 : ∀ i ρ T, Φ i ρ T [] = 0)
    (hD : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = true → Φ i ρ T (pre ++ [s]) + δ ≤ Φ i ρ T pre)
    (hAs : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isStageStep s = true → Φ i ρ T (pre ++ [s]) ≤ Φ i ρ T pre + A)
    (hO : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = false → isStageStep s = false → Φ i ρ T (pre ++ [s]) ≤ Φ i ρ T pre)
    (hstage : ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.countP isStageStep ≤ T.card + 1) :
    ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j N₂ L Qw := by
  intro i _ j y hy
  obtain ⟨hy1, -⟩ := mem_sigma.mp hy
  obtain ⟨-, hyT⟩ := mem_sigma.mp hy1
  obtain ⟨hyF, hcard⟩ := mem_filter.mp hyT
  have hst := supWit_treeStars ks k D (F i) query sat y.1 hyF
  have hj : ((TreeSide.ofLog (fun ρ _ => F i ρ)
        (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
        (tagRest i)).order y.1.1 y.1.2).length = j := by
    rw [← hcard]
    exact orderOf_length _ _ hst
  refine mkWordX_mem_wordsX _ _ _ _ _ (Wp i j) y hst hj (htag i y.1.1 y.1.2) ?_
  have hsat := sat_le_stage (Φ i y.1.1 y.1.2) δ A _ hA0 hδA (h0 i y.1.1 y.1.2)
    (hD i y.1.1 y.1.2 hyF) (hAs i y.1.1 y.1.2 hyF) (hO i y.1.1 y.1.2 hyF)
  rw [List.countP_reverse, List.countP_reverse] at hsat
  have := hstage i y.1.1 y.1.2 hyF
  rw [hcard] at this
  omega

end TheoremP.Mobius.Stage
