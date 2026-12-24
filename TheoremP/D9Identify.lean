module

public import TheoremP.D9Labels
public import TheoremP.D9Decoder

@[expose] public section

/-!
# The decoder identifies the stage's term (the edge steps of H-inj, first part)

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: F once built.

Prior art checked (22 Dec, 21:53 UTC): no file on main states the decoder's choice of term. The
set-level tests are the constants seat's `DenseOK`, `denseOK_pass` and `spurious_markOK`
(`D9Decoder`).

At each stage the encoder takes `candidate`, the first term that is `Eligible` at the stage's
state. The decoder cannot see that state. It takes `firstPass pass`, the first term passing its
own test `pass`, computed from `ρ′`, the steps decoded so far and the marks.

* `identify`: the decoder's first pass equals the encoder's candidate, given two conditions.
  **Completeness**: the winner passes (D3, `denseOK_pass`). **Soundness**: every earlier term
  that passes is `Eligible` at the stage's state (D4: a passing earlier term would have to use
  an unmarked fictitious edge, `spurious_markOK`).
* `identify_none`: if no term is eligible and passing implies eligibility, the decoder finds no
  term either.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Classical Matching TheoremP.Mobius.Leaves

variable {m n : ℕ}

/-- The decoder's choice: the first term passing `pass`, with its index. -/
def firstPass (pass : Term m n → Prop) : List (Term m n) → ℕ → Option (ℕ × Term m n)
  | [], _ => none
  | J :: Js, i => if pass J then some (i, J) else firstPass pass Js (i+1)

/-- **The decoder identifies the stage's term.** -/
theorem identify (Eset U : Finset (E m n)) (st : State m n) (pass : Term m n → Prop) :
    ∀ (L : List (Term m n)) (i0 i : ℕ) (J : Term m n),
      candidate Eset U st L i0 = some (i, J) → pass J →
      (∀ j, i0 ≤ j → j < i → ∀ J', L[j - i0]? = some J' → pass J' → Eligible Eset U st J') →
      firstPass pass L i0 = some (i, J) := by
  intro L
  induction L with
  | nil => intro _ _ _ h; simp [candidate] at h
  | cons J₀ L ih =>
    intro i0 i J hc hp hs
    by_cases hE : Eligible Eset U st J₀
    · simp only [candidate, hE, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [firstPass, hp]
    · simp only [candidate, hE, ite_false] at hc
      have hi := (cand_some Eset U st L (i0+1) i J hc).1
      have hnp : ¬ pass J₀ := fun h => hE (hs i0 le_rfl (by omega) J₀ (by simp) h)
      simp only [firstPass, hnp, ite_false]
      refine ih (i0+1) i J hc hp fun j hj hji J' hJ' hp' => hs j (by omega) hji J' ?_ hp'
      have : j - i0 = (j - (i0+1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hJ'

/-- **No eligible term, no decoded term.** -/
theorem identify_none (Eset U : Finset (E m n)) (st : State m n) (pass : Term m n → Prop) :
    ∀ (L : List (Term m n)) (i0 : ℕ), candidate Eset U st L i0 = none →
      (∀ J ∈ L, pass J → Eligible Eset U st J) → firstPass pass L i0 = none := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons J₀ L ih =>
    intro i0 hc hs
    have hE : ¬ Eligible Eset U st J₀ := cand_none Eset U st (J₀ :: L) i0 hc J₀ (by simp)
    simp only [candidate, hE, ite_false] at hc
    have hnp : ¬ pass J₀ := fun h => hE (hs J₀ (by simp) h)
    simp only [firstPass, hnp, ite_false]
    exact ih (i0+1) hc fun J hJ => hs J (by simp [hJ])

/-! ## The decoder's test -/

/-- **The decoder's test** on its known matching `D` (in the code: `ρ′` minus the marked
fictitious edges, restricted to what the decoder has placed so far). The dense test is that
every dense vertex of `J` is covered in `D` by an allowed edge (the constants seat's
`DenseOK`). The diffuse test is that `D` avoids `C(J)` (`DiffuseTest`). -/
def pass (D : Finset (E m n)) (J : Term m n) : Prop :=
  TheoremP.Mobius.Deferred.DenseOK J.H J.A D ∧ TheoremP.Mobius.Deferred.DiffuseTest J.C D

/-- **Completeness (D3), the winner passes.** The winner is `Decided` at the stage's state
`st`: each dense vertex is covered by an allowed edge of `st.P ∩ U`, and `C(J)` avoids
`st.P`. Hence `J` passes on any `D` with `st.P ∩ U ⊆ D ⊆ st.P`. -/
theorem pass_of_decided {Eset U D : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : Decided Eset U st J) (hlo : st.P ∩ U ⊆ D) (hhi : D ⊆ st.P) : pass D J :=
  ⟨fun w hw => by
    obtain ⟨e, he, h1, h2⟩ := h.2 w hw
    exact ⟨e, hlo he, h1, h2⟩,
   Finset.disjoint_of_subset_right hhi h.1.2.2⟩

/-- **The decoder identifies the stage's term**, with the decoder's test `pass D`.
Completeness is discharged by `pass_of_decided`. Soundness, that an earlier passing term is
eligible, is the remaining hypothesis (D4). -/
theorem identify_pass (Eset U D : Finset (E m n)) (st st' : State m n) (L : List (Term m n))
    (i : ℕ) (J : Term m n) (hc : candidate Eset U st L 0 = some (i, J))
    (hdec : Decided Eset U st' J) (hlo : st'.P ∩ U ⊆ D) (hhi : D ⊆ st'.P)
    (hsound : ∀ j < i, ∀ J', L[j]? = some J' → pass D J' → Eligible Eset U st J') :
    firstPass (pass D) L 0 = some (i, J) :=
  identify Eset U st (pass D) L 0 i J hc (pass_of_decided hdec hlo hhi)
    fun j _ hj J' hJ' hp => hsound j hj J' (by simpa using hJ') hp

/-- Completeness with `D = st.P`. When the decoder has rebuilt the stage's `P`, the bounds
`st.P ∩ U ⊆ D ⊆ st.P` hold trivially. So the D bounds come down to the replay: the
decoder recomputes `st.P` from `ρ′` and the decoded steps. -/
theorem pass_of_decided_P {Eset U : Finset (E m n)} {st : State m n} {J : Term m n}
    (h : Decided Eset U st J) : pass st.P J :=
  pass_of_decided h Finset.inter_subset_left le_rfl

end TheoremP.Mobius.Stage
