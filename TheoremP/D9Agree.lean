module

public import TheoremP.D9HinjSplit

@[expose] public section

/-!
# The decoder on the full board agrees with the ρ-path (option 2, the agreement statement)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

Lead's ruling (option 2): the decoder works with `ρ′` on the full board and never needs `ρ`
before the end (MS l.104–120: "Every edge covering H(J) in ρ∪E is either in ρ, a prior tagged
discovery, or committed …"; "By removing all identified commitments and fictitious blocks from
ρ′ … the decoder obtains ρ and T"). The tree, by contrast, runs on `ρ`'s free board with the
restricted family. The two are linked by restricting the terms:

* `Term.pull r J`: the term `J` of the full board restricted by `r`. Its dense vertices are the
  free ones (`r.heavy`), its allowed sets are pulled back (`r.residual`), and so is `C`.
* `Alive r J`: `r` does not kill `J`. Every `r.fixed` edge at a dense vertex is allowed, and
  `C(J)` avoids `r.fixed`.
* `passEFull r Eset U Pst seg J` is the decoder's two-matching test on the full board, where
  the matchings are `r.extend` of the restricted ones.
* **`passE_pull`** (agreement at one term): `passEFull r … J ↔ passE … (Term.pull r J)` for
  alive `J`.
* **`firstPass_pull`** (agreement at a stage): the full-board scan of the base family `Fb` finds
  the same index and the same (pulled) term as the restricted scan of `Fb.map (Term.pull r)`.
  Together with `identify` (`HSound` plus completeness), the decoder's full-board scan returns
  the ρ-path's candidate at every stage.

What this does not cover: the decoder sees `ρ′ ⊇ r.extend (…)` with future commitments and
unidentified fictitious edges still inside. Removing them is the l.106 mark argument (constants
seat, `passE` form). `rho_of_fixed` is not needed here. It is used only at the `base` step, to
get `ρ = canon ρ.fixed` from `ρ.fixed = ρ′ ∖ (identified added edges)`.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {a b m n : ℕ}

/-- A full-board term restricted by `r`. -/
def Term.pull (r : Restriction a b m n) (J : Term a b) : Term m n :=
  ⟨r.heavy J.H, fun w => r.residual (J.A (r.vertex w)), r.residual J.C⟩

/-- `r` does not kill `J`. -/
def Alive (r : Restriction a b m n) (J : Term a b) : Prop :=
  (∀ w ∈ J.H, ∀ e ∈ r.fixed, At w e → e ∈ J.A w) ∧ Disjoint r.fixed J.C

/-- The decoder's two-matching test on the full board. -/
def passEFull (r : Restriction a b m n) (Eset U Pst seg : Finset (E m n)) (J : Term a b) :
    Prop :=
  DenseOK J.H J.A (r.extend ((Pst ∩ Eset ∩ U) ∪ seg)) ∧
  (∀ e ∈ Pst, e ∈ Eset → e ∉ U → ∀ w ∈ J.H, At w (r.edge e) → r.edge e ∉ J.A w) ∧
  Disjoint J.C (r.extend (Pst ∪ seg))

lemma mem_pullH (r : Restriction a b m n) (J : Term a b) (w : Vtx m n) :
    w ∈ (Term.pull r J).H ↔ r.vertex w ∈ J.H := by
  simp [Term.pull, Restriction.heavy]
lemma mem_pullA (r : Restriction a b m n) (J : Term a b) (w : Vtx m n) (f : E m n) :
    f ∈ (Term.pull r J).A w ↔ r.edge f ∈ J.A (r.vertex w) := by
  simp [Term.pull, Restriction.residual]

lemma denseOK_pull (r : Restriction a b m n) (J : Term a b) (hal : Alive r J)
    (D : Finset (E m n)) :
    DenseOK J.H J.A (r.extend D) ↔ DenseOK (Term.pull r J).H (Term.pull r J).A D := by
  constructor
  · intro h w hw
    obtain ⟨e, he, hat, hA⟩ := h (r.vertex w) ((mem_pullH r J w).mp hw)
    rcases mem_union.mp he with h1 | h2
    · exact False.elim (r.free w e h1 hat)
    · obtain ⟨f, hf, rfl⟩ := mem_map.mp h2
      exact ⟨f, hf, (r.incident f w).mp hat, (mem_pullA r J _ _).mpr hA⟩
  · intro h w hw
    by_cases hfr : Free r.fixed w
    · obtain ⟨w', rfl⟩ := r.covers hfr
      obtain ⟨f, hf, hat, hA⟩ := h w' ((mem_pullH r J _).mpr hw)
      exact ⟨r.edge f, mem_union_right _ (mem_map.mpr ⟨f, hf, rfl⟩),
        (r.incident f w').mpr hat, (mem_pullA r J _ _).mp hA⟩
    · unfold Free at hfr
      push Not at hfr
      obtain ⟨e, he, hat⟩ := hfr
      exact ⟨e, mem_union_left _ he, hat, hal.1 w hw e he hat⟩

lemma diffuse_pull (r : Restriction a b m n) (J : Term a b) (hal : Alive r J)
    (D : Finset (E m n)) :
    Disjoint J.C (r.extend D) ↔ Disjoint (Term.pull r J).C D := by
  rw [disjoint_comm, r.avoid D J.C, disjoint_comm (a := D)]
  exact ⟨fun h => h.2, fun h => ⟨hal.2, h⟩⟩

/-- **Agreement at one term.** -/
theorem passE_pull (r : Restriction a b m n) (J : Term a b) (hal : Alive r J)
    (Eset U Pst seg : Finset (E m n)) :
    passEFull r Eset U Pst seg J ↔ passE Eset U Pst seg (Term.pull r J) := by
  unfold passEFull passE
  rw [denseOK_pull r J hal, diffuse_pull r J hal]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h e he heE heU w hw hat hA
    exact h e he heE heU (r.vertex w) ((mem_pullH r J w).mp hw) ((r.incident e w).mpr hat)
      ((mem_pullA r J _ _).mp hA)
  · intro h e he heE heU w hw hat hA
    have hfr : Free r.fixed w := fun f hf hf' => by
      rcases w with v | c'
      · exact (r.separate hf e).1 (by simp [At] at hat hf'; rw [hf', hat])
      · exact (r.separate hf e).2 (by simp [At] at hat hf'; rw [hf', hat])
    obtain ⟨w', rfl⟩ := r.covers hfr
    exact h e he heE heU w' ((mem_pullH r J _).mpr hw) ((r.incident e w').mp hat)
      ((mem_pullA r J _ _).mpr hA)

/-- **Killed terms never pass on the full board** (referee, PR 928). If `C(J)` meets `r.fixed`,
the diffuse test fails. If a forbidden `r.fixed` edge sits at a dense vertex `w`, then no other
edge of `r.extend X` is at `w` (`r.fixed` is a matching and `r.separate`), so the dense test
fails. This holds for any `X`. -/
theorem killed_not_denseFull (r : Restriction a b m n) (J : Term a b) (X : Finset (E m n))
    (hk : ∃ w ∈ J.H, ∃ f ∈ r.fixed, At w f ∧ f ∉ J.A w) : ¬ DenseOK J.H J.A (r.extend X) := by
  obtain ⟨w, hw, f, hf, hat, hA⟩ := hk
  intro h
  obtain ⟨e, he, hat', hA'⟩ := h w hw
  rcases mem_union.mp he with h1 | h2
  · have : e = f := by
      have hv := r.valid e h1 f hf
      rcases w with v | c'
      · simp only [At] at hat hat'
        exact Prod.ext (hat'.trans hat.symm) (hv.1 (hat'.trans hat.symm))
      · simp only [At] at hat hat'
        exact Prod.ext (hv.2 (hat'.trans hat.symm)) (hat'.trans hat.symm)
    exact hA (this ▸ hA')
  · obtain ⟨g, -, rfl⟩ := mem_map.mp h2
    have hs := r.separate hf g
    rcases w with v | c'
    · simp only [At] at hat hat'; exact hs.1 (hat.trans hat'.symm)
    · simp only [At] at hat hat'; exact hs.2 (hat.trans hat'.symm)

theorem killed_not_passFull (r : Restriction a b m n) (J : Term a b) (hk : ¬ Alive r J)
    (Eset U Pst seg : Finset (E m n)) : ¬ passEFull r Eset U Pst seg J := by
  intro h
  unfold Alive at hk
  rw [not_and_or] at hk
  rcases hk with hk | hk
  · push Not at hk
    obtain ⟨w, hw, f, hf, hat, hA⟩ := hk
    exact killed_not_denseFull r J _ ⟨w, hw, f, hf, hat, hA⟩ h.1
  · apply hk
    exact disjoint_comm.1 (Finset.disjoint_of_subset_right subset_union_left h.2.2)

/-- The scan commutes with mapping the family. -/
lemma firstPass_map {α : Type} (p : Term m n → Prop) (f : α → Term m n) (q : α → Prop)
    (hq : ∀ x, q x ↔ p (f x)) :
    ∀ (L : List α) (i0 : ℕ) (i : ℕ) (J : Term m n),
      firstPass p (L.map f) i0 = some (i, J) ↔
        ∃ x, (L[i - i0]? = some x ∧ i0 ≤ i ∧ f x = J) ∧ p (f x) ∧
          ∀ j, i0 ≤ j → j < i → ∀ y, L[j - i0]? = some y → ¬ q y := by
  intro L
  induction L with
  | nil => intro i0 i J; simp [firstPass]
  | cons x L ih =>
    intro i0 i J
    by_cases hx : p (f x)
    · simp only [List.map_cons, firstPass, hx, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨x, ⟨by simp, le_rfl, rfl⟩, hx, fun j h1 h2 => by omega⟩
      · rintro ⟨y, ⟨hy, hi, rfl⟩, hpy, hno⟩
        by_contra hne
        have hlt : i0 < i ∨ i = i0 := by omega
        rcases hlt with hlt | heq
        · exact hno i0 le_rfl hlt x (by simp) ((hq x).2 hx)
        · subst heq; simp at hy; subst hy; exact hne ⟨rfl, rfl⟩
    · simp only [List.map_cons, firstPass, hx, ite_false]
      rw [ih (i0+1) i J]
      constructor
      · rintro ⟨y, ⟨hy, hi, rfl⟩, hpy, hno⟩
        refine ⟨y, ⟨?_, by omega, rfl⟩, hpy, fun j h1 h2 z hz => ?_⟩
        · have : i - i0 = (i - (i0+1)) + 1 := by omega
          rw [this, List.getElem?_cons_succ]; exact hy
        · by_cases hj : j = i0
          · subst hj; simp at hz; subst hz; exact fun h => hx ((hq _).1 h)
          · have : j - i0 = (j - (i0+1)) + 1 := by omega
            rw [this, List.getElem?_cons_succ] at hz
            exact hno j (by omega) h2 z hz
      · rintro ⟨y, ⟨hy, hi, rfl⟩, hpy, hno⟩
        have hi' : i0 + 1 ≤ i := by
          by_contra h
          have : i = i0 := by omega
          subst this; simp at hy; subst hy; exact hx hpy
        refine ⟨y, ⟨?_, hi', rfl⟩, hpy, fun j h1 h2 z hz => hno j (by omega) h2 z ?_⟩
        · have : i - i0 = (i - (i0+1)) + 1 := by omega
          rw [this, List.getElem?_cons_succ] at hy; exact hy
        · have : j - i0 = (j - (i0+1)) + 1 := by omega
          rw [this, List.getElem?_cons_succ]; exact hz

/-- **Agreement at a stage.** The restricted scan (the ρ-path's decoder test, which
`identify` ties to the ρ-path's `candidate`) finds index `i` and term `J` exactly when the
full-board scan of the base family finds a term at index `i` that pulls back to `J`. -/
theorem firstPass_pull (r : Restriction a b m n) (Fb : List (Term a b))
    (hal : ∀ x ∈ Fb, Alive r x) (Eset U Pst seg : Finset (E m n)) (i : ℕ) (J : Term m n) :
    firstPass (passE Eset U Pst seg) (Fb.map (Term.pull r)) 0 = some (i, J) ↔
      ∃ x, (Fb[i]? = some x ∧ Term.pull r x = J) ∧ passEFull r Eset U Pst seg x ∧
        ∀ j < i, ∀ y, Fb[j]? = some y → ¬ passEFull r Eset U Pst seg y := by
  rw [firstPass_map (passE Eset U Pst seg) (Term.pull r) (fun x => passE Eset U Pst seg
    (Term.pull r x)) (fun _ => Iff.rfl) Fb 0 i J]
  simp only [Nat.sub_zero, zero_le, true_and]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, hp, hno⟩
    have hxm : x ∈ Fb := List.mem_of_getElem? hx
    refine ⟨x, ⟨hx, rfl⟩, (passE_pull r x (hal x hxm) _ _ _ _).2 hp, fun j hj y hy h => ?_⟩
    exact hno j trivial hj y hy ((passE_pull r y (hal y (List.mem_of_getElem? hy)) _ _ _ _).1 h)
  · rintro ⟨x, ⟨hx, rfl⟩, hp, hno⟩
    have hxm : x ∈ Fb := List.mem_of_getElem? hx
    refine ⟨x, ⟨hx, rfl⟩, (passE_pull r x (hal x hxm) _ _ _ _).1 hp, fun j _ hj y hy h => ?_⟩
    exact hno j hj y hy ((passE_pull r y (hal y (List.mem_of_getElem? hy)) _ _ _ _).2 h)


/-- The scan on base-family terms (same as `firstPass`, on `Term a b`). -/
def firstPassB (pass : Term a b → Prop) : List (Term a b) → ℕ → Option (ℕ × Term a b)
  | [], _ => none
  | J :: Js, i => if pass J then some (i, J) else firstPassB pass Js (i+1)

lemma firstPassB_ge (p : Term a b → Prop) :
    ∀ (L : List (Term a b)) (i0 i : ℕ) (J : Term a b), firstPassB p L i0 = some (i, J) →
      i0 ≤ i := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp [firstPassB] at h
  | cons x L ih =>
    intro i0 i J h
    simp only [firstPassB] at h
    split_ifs at h with hp
    · cases h; exact le_rfl
    · exact (Nat.le_succ i0).trans (ih _ _ _ h)

lemma firstPass_ge (p : Term m n → Prop) :
    ∀ (L : List (Term m n)) (i0 i : ℕ) (J : Term m n), firstPass p L i0 = some (i, J) → i0 ≤ i := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp [firstPass] at h
  | cons x L ih =>
    intro i0 i J h
    simp only [firstPass] at h
    split_ifs at h with hp
    · cases h; exact le_rfl
    · exact (Nat.le_succ i0).trans (ih _ _ _ h)

/-- The restricted family of a stage: the alive base terms, pulled. Stages are indexed by
position in this list (referee, PR 928). -/
def aliveFamily (r : Restriction a b m n) (Fb : List (Term a b)) : List (Term m n) :=
  (Fb.filter fun x => decide (Alive r x)).map (Term.pull r)

/-- **`firstPass_pull`, all of `Fb`** (referee, PR 928). The decoder's full-board scan of the
whole base family `Fb` with `passEFull` finds term `x` at position `i` exactly when the restricted
scan of `aliveFamily r Fb` finds `Term.pull r x` at position `#(alive terms before i)`. Killed
terms never pass (`killed_not_passFull`), so no `Alive` hypothesis is needed. -/
theorem firstPass_pull_all (r : Restriction a b m n) (Eset U Pst seg : Finset (E m n)) :
    ∀ (Fb : List (Term a b)) (i0 i0' : ℕ),
      firstPass (passE Eset U Pst seg) (aliveFamily r Fb) i0 =
        (firstPassB (passEFull r Eset U Pst seg) Fb i0').map (fun p =>
          (i0 + ((Fb.take (p.1 - i0')).filter fun x => decide (Alive r x)).length,
            Term.pull r p.2)) := by
  intro Fb
  induction Fb with
  | nil => intro _ _; rfl
  | cons x L ih =>
    intro i0 i0'
    by_cases hal : Alive r x
    · have hpe := passE_pull r x hal Eset U Pst seg
      by_cases hp : passEFull r Eset U Pst seg x
      · simp [aliveFamily, List.filter_cons, hal, firstPass, firstPassB, hp, hpe.1 hp]
      · have hp' : ¬ passE Eset U Pst seg (Term.pull r x) := fun h => hp (hpe.2 h)
        have e1 : firstPass (passE Eset U Pst seg) (aliveFamily r (x :: L)) i0 =
            firstPass (passE Eset U Pst seg) (aliveFamily r L) (i0 + 1) := by
          simp [aliveFamily, List.filter_cons, hal, firstPass, hp']
        have e2 : firstPassB (passEFull r Eset U Pst seg) (x :: L) i0' =
            firstPassB (passEFull r Eset U Pst seg) L (i0' + 1) := by
          simp [firstPassB, hp]
        rw [e1, e2, ih (i0+1) (i0'+1)]
        rcases hq : firstPassB (passEFull r Eset U Pst seg) L (i0' + 1) with _ | ⟨k, y⟩
        · rfl
        · have hk := firstPassB_ge _ L _ _ _ hq
          obtain ⟨d, rfl⟩ : ∃ d, k = i0' + 1 + d := ⟨k - (i0'+1), by omega⟩
          simp only [Option.map_some]
          have : i0' + 1 + d - i0' = d + 1 := by omega
          rw [this, List.take_succ_cons, List.filter_cons, ite_cond_eq_true _ _ (by simpa using hal)]
          simp; omega
    · have hp : ¬ passEFull r Eset U Pst seg x := killed_not_passFull r x hal Eset U Pst seg
      have e1 : aliveFamily r (x :: L) = aliveFamily r L := by
        simp [aliveFamily, List.filter_cons, hal]
      have e2 : firstPassB (passEFull r Eset U Pst seg) (x :: L) i0' =
          firstPassB (passEFull r Eset U Pst seg) L (i0' + 1) := by
        simp [firstPassB, hp]
      rw [e1, e2, ih i0 (i0'+1)]
      rcases hq : firstPassB (passEFull r Eset U Pst seg) L (i0' + 1) with _ | ⟨k, y⟩
      · rfl
      · have hk := firstPassB_ge _ L _ _ _ hq
        obtain ⟨d, rfl⟩ : ∃ d, k = i0' + 1 + d := ⟨k - (i0'+1), by omega⟩
        simp only [Option.map_some]
        have : i0' + 1 + d - i0' = d + 1 := by omega
        rw [this, List.take_succ_cons, List.filter_cons, ite_cond_eq_false _ _ (by simpa using hal)]
        simp

/-- `firstPassB` is `firstPass` at the base board. -/
lemma firstPassB_eq (p : Term a b → Prop) :
    ∀ (L : List (Term a b)) (i0 : ℕ), firstPassB p L i0 = firstPass p L i0 := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons x L ih => intro i0; simp only [firstPassB, firstPass, ih]

end TheoremP.Mobius.Stage
