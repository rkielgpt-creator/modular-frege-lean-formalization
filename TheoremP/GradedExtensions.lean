module

public import TheoremP.GradedSurplus
public import TheoremP.GradedResults
public import TheoremP.GradedCodes

@[expose] public section

noncomputable section
namespace TheoremP.Graded
open ModFrege Real
variable {p d r N B : ℕ} [Fact p.Prime]

theorem packed_surplus (hd : 1 ≤ d) (hN : tightCost p d r + (B-1)*unitCost p d r ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,hb,hn,hu,_,hl⟩ := cert p d r hd
  let k := (B-1) / b + 1
  have hk : B ≤ k*b := by
    have := Nat.mod_lt (B-1) (show 0 < b from hb)
    have := Nat.div_add_mod (B-1) b
    unfold k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((B-1)/b)]
    omega
  have hf : k*n ≤ N := by
    calc
      k*n = n + (B-1)/b*n := by unfold k; ring
      _ ≤ tightCost p d r + (B-1)/b*(b*unitCost p d r) :=
        Nat.add_le_add hn (Nat.mul_le_mul_left _ hu)
      _ ≤ tightCost p d r + (B-1)*unitCost p d r := by
        rw [← Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (B-1) b)) _
      _ ≤ N := hN
  exact hl (board_fphp p n b K k N B hf hk hF) l hdep href

theorem code_tight_size (hd : 1 ≤ d) (hN : 2 ≤ N)
    {m : Fin (N+1) → ℕ} (c : RowCode m (Fin N))
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (codedPHP c) l) :
    exp (((N:ℝ)/(2^89*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹) /
      (24*(p:ℝ)) - 1) ≤ (ModTree.size l:ℝ) := by
  exact graded_size hd (script_pos href) hN (fun _ hn => coded_tight hd hn c l hdep href)

theorem code_tight_depth (hd : 1 ≤ d) (hN : 2 ≤ N)
    {m : Fin (N+1) → ℕ} (c : RowCode m (Fin N))
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (codedPHP c) l) (k : ℕ) (hk : ModTree.size l ≤ N^k) :
    (4 + (log (N:ℝ) - log (2^89*(p:ℝ)^2)) /
      log (24*(p:ℝ)*(1+(k:ℝ)*log (N:ℝ)))) / 6 ≤ (d:ℝ) := by
  exact graded_depth hd (script_pos href) hN (fun _ hn => coded_tight hd hn c l hdep href) k hk

theorem code_size (hd : 1 ≤ d) (hB : 1 ≤ B)
    {m : Fin (N+B) → ℕ} (c : RowCode m (Fin N))
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (codedPHP c) l) :
    exp (min
      (((N:ℝ)/(2^90*((d:ℝ)+1)^2*(p:ℝ)^2)) ^ (((6*d-4 : ℕ) : ℝ)⁻¹))
      (((N:ℝ)/(2^60*((d:ℝ)+1)*(p:ℝ)*(B:ℝ))) ^ (((5*d-4 : ℕ) : ℝ)⁻¹))
      / (12*(p:ℝ)) - 1) ≤ (ModTree.size l : ℝ) := by
  apply invert_rate href
  intro r hlarge
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have hcost : N < tightCost p d r + B*unitCost p d r := by
    apply Nat.lt_of_not_ge
    intro h
    exact (not_lt_of_ge hlarge.le) (coded hd h c l hdep href)
  by_cases h : N < 2*tightCost p d r
  · refine (min_le_left _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : N ≤ 2^90*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4) := by
      refine h.le.trans_eq ?_
      unfold tightCost
      ring
    exact_mod_cast h'
  · refine (min_le_right _ _).trans (root_bound (by positivity) (by positivity) (by omega) ?_)
    have h' : N ≤ 2^60*(d+1)*p*B*(rate p (6*(r+1)))^(5*d-4) := by
      refine (show N ≤ 2*(B*unitCost p d r) by omega).trans_eq ?_
      unfold unitCost
      ring
    exact_mod_cast h'

end TheoremP.Graded
