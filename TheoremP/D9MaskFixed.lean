module

public import TheoremP.D9GlobalSweep
public import TheoremP.D9MarkIdentify

@[expose] public section

/-!
# Fixed original data for decoding a masked family

The tag is written relative to the second restriction. The full-board
decoder must use the same original lists for all such restrictions.
Discarding the unused entries commutes with every odd-family operation.
This gives pointwise equality of the full decoder tests and agreement
of the filtered lists at every surviving source index.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

variable {a d m n b : ℕ}

/-- Canonical representative of a term with no unused data. -/
def Term.clean (J : Term a d) : Term a d :=
  {J with A := fun w => if w ∈ J.H then J.A w else ∅}

lemma clean_alive (ρ : Restriction a d m n) (J : Term a d) :
    Alive ρ J.clean ↔ Alive ρ J := by
  simp (config := {contextual := true}) only [Alive, Term.clean, ite_true]

lemma clean_passMFull (ρ : Restriction a d m n) (J : Term a d)
    (Eset U P seg Fc Fi Mk : Finset (E m n)) :
    passMFull ρ Eset U P seg Fc Fi Mk J.clean ↔ passMFull ρ Eset U P seg Fc Fi Mk J := by
  simp (config := {contextual := true}) only [passMFull, DenseOK, Term.clean, ite_true]

lemma clean_passEFull (ρ : Restriction a d m n) (J : Term a d)
    (Eset U P seg : Finset (E m n)) :
    passEFull ρ Eset U P seg J.clean ↔ passEFull ρ Eset U P seg J := by
  simp (config := {contextual := true}) only [passEFull, DenseOK, Term.clean, ite_true]

lemma clean_diff (J : Term a d) :
    (Leaves.diffTerm J).clean = (Leaves.diffTerm J.clean).clean := by
  simp [Leaves.diffTerm,Term.clean]

private lemma clean_odd (N q : ℕ) (xs : List (Term a d)) :
    (Leaves.oddFN N xs q).map Term.clean =
      (Leaves.oddFN N (xs.map Term.clean) q).map Term.clean := by
  have hclean (J : Term a d) : J.clean.clean = J.clean := by
    simp [Term.clean]
    funext w; split_ifs <;> rfl
  have hnil : (Leaves.termNil : Term a d).clean = Leaves.termNil := by
    simp [Term.clean, Leaves.termNil]
  have hd (j : ℕ) : (xs.map Term.clean).getD j Leaves.termNil =
      (xs.getD j Leaves.termNil).clean := by
    simpa only [hnil] using List.getD_map (n := j) xs Leaves.termNil Term.clean
  have hdif (J : Term a d) : (Leaves.diffTerm J.clean).clean = (Leaves.diffTerm J).clean :=
    (clean_diff J).symm
  have he : (Term.clean ∘ Term.clean : Term a d → Term a d) = Term.clean := funext hclean
  unfold Leaves.oddFN Leaves.oddKind
  split_ifs <;> simp only [List.map_append, List.map_cons, List.map_nil, List.map_take,
    List.map_map, he, hd, hdif, hclean]

private lemma clean_filtered (ρ : Restriction a d m n) (xs : List (Term a d)) :
    (xs.filter fun J => decide (Alive ρ J)).map Term.clean =
      (xs.map Term.clean).filter fun J => decide (Alive ρ J) := by
  simp only [List.filter_map, Function.comp_def, clean_alive]

variable (code : MaskCode m n b) (ρ : Restriction (m+b) m (n+b) n)

theorem MaskCode.clean_mark (J : Term (m+b) m) :
    (code.mark ρ J).clean = J.clean := by
  simp [Term.clean, MaskCode.mark]
  funext w; split_ifs <;> rfl

/-- Before filtering, this gives exactly the *fixed* decoder list,
with the same order and multiplicities, for every second restriction. -/
theorem MaskCode.clean_oddFN (N q : ℕ) (xs : List (Term (m+b) m)) :
    (Leaves.oddFN N (xs.map (code.mark ρ)) q).map Term.clean =
      (Leaves.oddFN N xs q).map Term.clean := by
  rw [clean_odd, List.map_map, show Term.clean ∘ code.mark ρ = Term.clean from
    funext (code.clean_mark ρ)]
  exact (clean_odd _ _ _).symm

/-- The equality is preserved by filtering for survival at `ρ`. -/
theorem MaskCode.clean_originals {ι : Type} (r : ℕ) (Lb : ι → List (Term (m+b) m))
    (i : ι × Fin (5 * 2^r + 2)) :
    (code.originals r Lb i ρ).map Term.clean =
    ((Leaves.oddFN (2^r) (Lb i.1) i.2).filter fun J => decide (Alive ρ J)).map Term.clean := by
  rw [MaskCode.originals, clean_filtered, clean_filtered, code.clean_oddFN]

lemma clean_stages (xs : List (Term a d)) :
    ∀ pre : List (Step m n), stageOrig (xs.map Term.clean) pre =
      (stageOrig xs pre).map Term.clean
  | [] => rfl
  | s :: l => by
    have ih := clean_stages xs l
    cases s with
    | stage i =>
      cases h : xs[i]? <;> simp [stageOrig,h,ih]
    | _ => exact ih

lemma clean_union : ∀ xs : List (Term a d), unionC (xs.map Term.clean) = unionC xs
  | [] => rfl
  | J :: xs => congrArg (J.C ∪ ·) (clean_union xs)

/-- In particular the original saturation graph can be computed without
the mask, even at prefixes with repeated or padded source indices. -/
theorem MaskCode.fixed_union {ι : Type} (r : ℕ) (Lb : ι → List (Term (m+b) m))
    (i : ι × Fin (5 * 2^r + 2)) (pre : List (Step (n+b) n)) :
    unionC (stageOrig (code.originals r Lb i ρ) pre) =
    unionC (stageOrig ((Leaves.oddFN (2^r) (Lb i.1) i.2).filter
      fun J => decide (Alive ρ J)) pre) := by
  have he := congrArg (fun xs => unionC (stageOrig xs pre)) (code.clean_originals ρ r Lb i)
  simpa only [clean_stages,clean_union] using he

/-- A decoder scan on the fixed originals accepts exactly the same
positions as it would on the tagged originals. The test restriction
may even differ from the one used to attach the tags. -/
theorem MaskCode.fixed_scan (N q : ℕ) (xs : List (Term (m+b) m))
    (τ : Restriction (m+b) m a d) (Eset U P seg Fc Fi Mk : Finset (E a d)) :
    let accept := fun J => decide (passMFull τ Eset U P seg Fc Fi Mk J)
    (Leaves.oddFN N (xs.map (code.mark ρ)) q).map accept =
      (Leaves.oddFN N xs q).map accept := by
  intro accept
  have h : accept ∘ Term.clean = accept := by
    funext J; simp only [Function.comp_apply, accept, clean_passMFull]
  simpa only [List.map_map, h] using congrArg (List.map accept) (code.clean_oddFN ρ N q xs)

end TheoremP.Mobius.Stage
