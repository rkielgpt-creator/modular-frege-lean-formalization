module

public import TheoremP.D9PaidRun
public import TheoremP.D9PackedAnswers

@[expose] public section

/-!
# A single packed word for the full counted domain

Choose one stream per input on the required fiber. Outside that fiber
we extend by empty data. No premise about a successful class or mark
reader is used. The remaining external information is the ordered layout
at encoding time and the sequence of earlier views at decoding time.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame

variable {m n b t : ℕ}
set_option maxHeartbeats 3200000

variable {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}



local notation "base" => (fun _ : Y => ())
local notation "Prm" => WordParamsX Rs (n+b) n j (2*n) L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

theorem paid_word [NeZero (2*n)] (hb : b ≤ n) (ht : 0 < t) (hj : 2^20*t ≤ j)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t)
    (W : Prm) (E₀ U : Y → Finset Full) (layout : Y → List Frm)
    (records : Y → Fin j → ChronoField) :
    ∃ (ds : Y → Feed m b t) (u : Counts baseSide j),
      let out := fullWord ks k D (F i) query sat bit tags W ht hj E₀ U ds layout records u
      ∀ y : Y, eligible y → y.1.2.card = j → Ordered (layout y) →
        (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect (layout y) →
        let w := mkWordX baseSide out y
        BlockReads ht hj w (visibleAt ks k D (F i) query sat bit tags out y) (supportAt y)
          (E₀ y) (U y) (withFlags E₀ U ds layout y) (layout y) (records y) (u y).val ∧
        ∃ (bs : List (List (MarkDigit t))) (R : Finset Full),
          RealRun ks k D c Lb i query sat base bit y bs R ∧
          (ds y).marked = R.image (oriented y) ∧
          readPaid ht hj (fixedList r Lb i) (views ks k D c Lb i query sat base bit y) w =
            some (R,sources ks k D c Lb i query sat y,(ds y).marked) ∧
          Prefixes ks k D c Lb i query sat base bit ht hj y bs R w := by
  have all : ∀ y : Y, ∃ (bs : List (List (MarkDigit t))) (R : Finset Full)
      (u : MarkCounts j (tagCount (tagAt baseSide y (j := j)) 0)),
      eligible y → y.1.2.card = j →
      RealRun ks k D c Lb i query sat base bit y bs R ∧
      (R.image (oriented y)) ⊆ (((cs) y).map y.1.1.vertex).toFinset ∧
      ∀ (flags : ℕ → Fin 4) (w : SplitWord j (2*n) L t),
        Reads ht hj w (markFeed ks k D c Lb i query sat y ht R bs.flatten flags)
          (layout y) (records y) u.val →
        readPaid ht hj (fixedList r Lb i) (views ks k D c Lb i query sat base bit y) w =
          some (R,sources ks k D c Lb i query sat y,R.image (oriented y)) ∧
        Prefixes ks k D c Lb i query sat base bit ht hj y bs R w := by
    intro y
    by_cases h : eligible y ∧ y.1.2.card = j
    · obtain ⟨bs,R,u,hr,_,hm,hw⟩ := paid_run (Jt := Jt) (θ := θ) (N₂ := 2*n) (L := L)
        ks k D c Lb i query sat base bit ht hj hL hQ y h.1 h.2
      exact ⟨bs,R,u,fun _ _ => ⟨hr,hm,fun flags => hw flags (layout y) (records y)⟩⟩
    · exact ⟨[],∅,⟨fun _ => 0,by simp⟩,fun hy he => (h ⟨hy,he⟩).elim⟩
  choose bs R u hall using all
  let ds := fun y => markFeed ks k D c Lb i query sat y ht (R y) (bs y).flatten (fun _ => 0)
  refine ⟨ds,u,?_⟩
  intro out y hy hyj ho hc w
  obtain ⟨hr,hm,hw⟩ := hall y hy hyj
  have hd : (ds y).marked ⊆ (collect (layout y)).toFinset := by
    rw [← hc,← centersAux_reverse]
    exact hm
  have hread := fullWord_reads ks k D (F i) query sat bit tags W ht hj E₀ U ds layout records u
    hb y hy.1 hyj (commitTagF_ne_zero ks k D F query sat i _ _) ho hc hd hy.2
  refine ⟨hread,bs y,R y,hr,rfl,?_⟩
  exact hw (withFlags E₀ U ds layout y).bits w hread.toReads

end TheoremP.Mobius.Stage.Ordinary
