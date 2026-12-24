module

public import TheoremP.D9ChronoLane
public import TheoremP.D9ClassOverlay
public import TheoremP.D9ScheduleLift

@[expose] public section

/-!
# Simultaneous chronological and physical placement

The role field comes from the selected cut. The base commitment,
saturation and residual indices are supplied in chronological order.
The partner stream is already in physical star order. First route the
three nonstar streams, then install the class tape, and finally encode
the schedule in the remaining space. None of the chronological reads
requires validity of the class layout.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.RoleWord
open Finset Classical Matching Deferred BlockCode ChronoLane ClassFrame

set_option maxHeartbeats 2500000
variable {m n b r j t N₂ L : ℕ} {δ ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j N₂ L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

variable (ks k D : ℕ)
    (F : δ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : δ × Fin (5 * 2^r + 2))

local notation "wit" => supWit ks k D (F i) query sat
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "restF" => commitTagF ks k D F query sat i
local notation "K" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
    (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF restF

def records (endsGroup : Y → Fin j → Bool) (y : Y) : Fin j → ChronoField :=
  Chrono.controls (witnessSeed ks k D F query sat i y.1.1 y.1.2)
    (witnessActive ks k D F query sat i y.1.1 y.1.2) y.1.2 (wit y.1).log (endsGroup y)

def tags (endsGroup : Y → Fin j → Bool) (y : Y) (u : Fin j) : Fin 4 :=
  chronoTag (records ks k D F query sat i endsGroup y u).2

variable (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L (21 * 2^141 * t)) (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Feed m b t)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List (ClassFrame Jt θ t)) (endsGroup : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Fin j → Bool)
    (sched : ∀ y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n), Schedule j (tagCount (tagAt (TreeSide.ofLog (fun ρ _ => F i ρ)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).log)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).used₀)
      (witnessSeedBit ks k D F query sat i) (commitTagF ks k D F query sat i)) y (j := j)) 0))

local notation "recF" => records ks k D F query sat i endsGroup
local notation "κF" => tags ks k D F query sat i endsGroup
local notation "placed" => place K W κF
local notation "baseW" => overlay K placed (install ht placed ds layout)
local notation "auxF" => (fun y => spill (ds y) ht (layout y) 0 0)


def assign : Prm := Scheduled.upgrade K baseW ht hj recF auxF sched

local notation "outW" => assign ks k D F query sat i W ht hj ds layout endsGroup sched

variable (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (hy : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hyj : y.1.2.card = j)


include hy hyj in
theorem order_spec : ((K).order y.1.1 y.1.2).Nodup ∧ ((K).order y.1.1 y.1.2).length = j := by
  have hst := supWit_treeStars ks k D (F i) query sat y.1 hy
  have hd := (f1_ofLog (fun ρ _ => F i ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
      (fun ρ T => (wit ⟨ρ,T⟩).used₀) bitF restF y hst).1
  refine ⟨hd,?_⟩
  rw [← List.toFinset_card_of_nodup hd]
  exact (congrArg Finset.card (orderOf_toFinset _ _ hst)).trans hyj

/-- Erase the dependent type of the schedule before comparing the two
packets. This avoids reducing the star count of either witness. -/
def packet (ht : 0 < t) (hj : 2^20*t ≤ j) (w : SplitWord j N₂ L t) :
    (Fin j → ChronoField) × TerminalBlock t × (Σ a, Schedule j a) :=
  ((Scheduled.read ht hj w).1,(Scheduled.read ht hj w).2.1,Scheduled.readSchedule ht hj w)

include hy hyj in
theorem read_roles : packet ht hj (mkWordX K outW y) =
    (recF y,auxF y,(⟨_,sched y⟩ : Σ a, Schedule j a)) := by
  obtain ⟨hd,hl⟩ := order_spec ks k D F query sat i y hy hyj
  have hr := Scheduled.read_upgrade K baseW ht hj recF auxF sched y hd hl
  unfold packet Scheduled.readSchedule assign
  rw [hr]
  simp only [mkWordX]

include hy hyj in
theorem read_index (u : Fin j) :
    let w := mkWordX K outW y
    (κF y u = 1 → readCommit w (κF y) u = some (W.cidx y u)) ∧
    (κF y u = 2 → readSat w (κF y) u = some (W.ex y u)) ∧
    (κF y u = 3 → readRes w (κF y) u = some (W.res y u)) := by
  intro w
  have hv : Valid (tagAt K y) (κF y) :=
    valid_supWit ks k D F query sat i bitF y hy hyj (endsGroup y)
  refine ⟨?_,?_,?_⟩
  · intro hu
    have h1 := (hv u).trans hu
    have hn : tagAt K y (route (tagAt K y) (κF y) u) ≠ 0 := by rw [h1]; decide
    simp only [readCommit,w,mkWordX,assign,Scheduled.upgrade,Scheduled.put,overlay,
      place,dite_eq_left h1,dite_eq_right hn,ite_eq_right hn,ite_eq_left h1,
      Equiv.symm_apply_apply]
  · intro hu
    simp only [readSat,w,mkWordX,mkWord,assign,Scheduled.upgrade,overlay,install,place,
      dite_eq_left ((hv u).trans hu),Equiv.symm_apply_apply]
  · intro hu
    simp only [readRes,w,mkWordX,mkWord,assign,Scheduled.upgrade,overlay,install,place,
      dite_eq_left ((hv u).trans hu),Equiv.symm_apply_apply]

theorem partner_eq (u : Fin j) : (outW).partner y u = W.partner y u := rfl

#print axioms read_index
#print axioms read_roles
end TheoremP.Mobius.Stage.RoleWord




