module

public import TheoremP.GradedMain
public import TheoremP.GradedHeadroomCost

@[expose] public section

noncomputable section
namespace TheoremP.Graded
open ModFrege Real BitPHP
variable {p d N m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem script_pos {σ : Type} {F : CNF σ} {l : ModTree.Script p σ}
    (href : ModTree.Refutes F l) : 1 ≤ ModTree.size l := by
  obtain ⟨u, rfl⟩ := href.2
  simp [ModTree.size,ModTree.Tree.size]

theorem php_size (hd : 1 ≤ d) (hN : 2 ≤ N)
    (l : ModTree.Script p (Var N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (PHP N) l) :
    exp (((N:ℝ)/(2^89*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹) /
      (24*(p:ℝ)) - 1) ≤ (ModTree.size l:ℝ) := by
  exact graded_size hd (script_pos href) hN (fun _ hn => unary hd hn (PHP_subset_FPHP N) l hdep href)

theorem php_depth (hd : 1 ≤ d) (hN : 2 ≤ N)
    (l : ModTree.Script p (Var N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (PHP N) l) (k : ℕ) (hk : ModTree.size l ≤ N^k) :
    (4 + (log (N:ℝ) - log (2^89*(p:ℝ)^2)) /
      log (24*(p:ℝ)*(1+(k:ℝ)*log (N:ℝ)))) / 6 ≤ (d:ℝ) := by
  exact graded_depth hd (script_pos href) hN (fun _ hn => unary hd hn (PHP_subset_FPHP N) l hdep href) k hk

theorem fphp_size (hd : 1 ≤ d) (hN : 2 ≤ N)
    (l : ModTree.Script p (Var N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (FPHP N) l) :
    exp (((N:ℝ)/(2^89*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹) /
      (24*(p:ℝ)) - 1) ≤ (ModTree.size l:ℝ) := by
  exact graded_size hd (script_pos href) hN (fun _ hn => unary hd hn (Set.Subset.refl _) l hdep href)

theorem fphp_depth (hd : 1 ≤ d) (hN : 2 ≤ N)
    (l : ModTree.Script p (Var N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (FPHP N) l) (k : ℕ) (hk : ModTree.size l ≤ N^k) :
    (4 + (log (N:ℝ) - log (2^89*(p:ℝ)^2)) /
      log (24*(p:ℝ)*(1+(k:ℝ)*log (N:ℝ)))) / 6 ≤ (d:ℝ) := by
  exact graded_depth hd (script_pos href) hN (fun _ hn => unary hd hn (Set.Subset.refl _) l hdep href) k hk

theorem binary_size (hd : 1 ≤ d) (hN : 2 ≤ (2^m : ℕ))
    (l : ModTree.Script p (BVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (bitPHP m) l) :
    exp ((((2^m : ℕ):ℝ)/(2^89*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹) /
      (24*(p:ℝ)) - 1) ≤ (ModTree.size l:ℝ) := by
  exact graded_size hd (script_pos href) hN (fun _ hn => binary hd hn l hdep href)

theorem binary_depth (hd : 1 ≤ d) (hN : 2 ≤ (2^m : ℕ))
    (l : ModTree.Script p (BVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (bitPHP m) l) (k : ℕ) (hk : ModTree.size l ≤ (2^m : ℕ)^k) :
    (4 + (log ((2^m : ℕ):ℝ) - log (2^89*(p:ℝ)^2)) /
      log (24*(p:ℝ)*(1+(k:ℝ)*log ((2^m : ℕ):ℝ)))) / 6 ≤ (d:ℝ) := by
  exact graded_depth hd (script_pos href) hN (fun _ hn => binary hd hn l hdep href) k hk

end TheoremP.Graded
