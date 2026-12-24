module

public import TheoremP.D9HinjSplit

@[expose] public section

/-!
# The l. 106 mark lemma in `passE` form

Prior art checked (23 Dec, 00:05 UTC): `D9Decoder.spurious_markOK` (constant seat, `Term`
form) proves the core for one dense matching `D`; `D9HinjSplit.passE` (second seat, referee's
two-matching fix, PR 897) is the decoder's test, with dense matching
`(Pst ∩ E ∩ U) ∪ seg`.  No `passE` form exists on main.  Neither file is edited.

The text: MixedSwitching (MS) at 31605cfd, l. 106: a term that passes the decoder's test on
the augmented matching but fails the true one has a dense vertex whose allowed cover is one of
the fictitious edges; the decoder marks it (spurious mark).

* `denseD`: the decoder's dense matching of `passE`.
* `mark_passE` (second seat's statement): if `J′` passes `passE` on the decoder's dense
  matching `D ⊇ M` (the true dense matching), `D ∖ Fi ⊆ M` (`Fi` the fictitious edges), and
  `J′` fails the true dense test on `M`, then some dense vertex `w` of `J′` has no allowed cover
  in `M`, has an allowed cover in `D ∩ Fi`, and **every** allowed cover of `w` in `D` is in `Fi`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {a c : ℕ}

/-- The decoder's dense matching in `passE`. -/
def denseD (Eset U Pst seg : Finset (E a c)) : Finset (E a c) := (Pst ∩ Eset ∩ U) ∪ seg

/-- **The l. 106 mark lemma, `passE` form.** -/
theorem mark_passE {Eset U Pst seg M Fi : Finset (E a c)} {J : Term a c}
    (hpass : passE Eset U Pst seg J) (_hcont : M ⊆ denseD Eset U Pst seg)
    (hsub : denseD Eset U Pst seg \ Fi ⊆ M) (hfail : ¬ DenseOK J.H J.A M) :
    ∃ w ∈ J.H, (¬ ∃ e ∈ M, At w e ∧ e ∈ J.A w) ∧
      (∃ e ∈ denseD Eset U Pst seg, e ∈ Fi ∧ At w e ∧ e ∈ J.A w) ∧
      ∀ e ∈ denseD Eset U Pst seg, At w e → e ∈ J.A w → e ∈ Fi := by
  obtain ⟨w, hw, hn, e, he, hF, h1, h2⟩ := spurious_markOK hpass.1 hfail hsub
  refine ⟨w, hw, hn, ⟨e, he, hF, h1, h2⟩, fun f hf g1 g2 => ?_⟩
  by_contra hfi
  exact hn ⟨f, hsub (mem_sdiff.mpr ⟨hf, hfi⟩), g1, g2⟩

end TheoremP.Mobius.Stage
