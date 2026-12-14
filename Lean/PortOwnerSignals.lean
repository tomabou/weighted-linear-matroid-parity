import PortOwnerProbe
import PortSeatHooks
/-! Recover eligibility from the resident route stripe. The stripe bit at a bud is never used. Arbitrary off-mask words cannot become a discovery. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}


namespace Arm
open PortChart.Exit.Station (splitKey splitPool splitPoolAt Backed)
open PortController (grand)
open PortSeat (Hooks handle depot)
open ParityGuard (Role)
variable {routes : Nat→List Nat} {row : Nat→Nat} {flag : Nat→Nat→Nat}
  {center d₀ : Nat}

def bits (x : Ctrl F P) (n R d i : Nat) := x.index (x.index (handle n R+d)+i)

def eligible (i d m bit : Nat) : Prop := i≠d ∧ (m=0 ∨ bit=1)

instance (i d m bit : Nat) : Decidable (eligible i d m bit) := by unfold eligible;infer_instance

def stance (i d m bit : Nat) : Option (Nat×Nat)→Role
  | none=>if i=d ∨ eligible i d m bit then .idle else .minus
  | some (_,gate)=>if gate=d then (if eligible i d m bit then .plus else .minus)
                    else (if i=d then .plus else .minus)

theorem flags (geo : Geometry u g g₁ w k (physical u.n) row) (hi : i∈g₁.axes)
    (on : w.sets k i=true) (key : q.key=splitKey u w k)
    (pack : pool=splitPool u w k routes)
    (inner : ∀j,Child w j k→∀l∈routes j,w.sets j l=true)
    (cache : Hooks x u.n R w routes) :
    i∈(pool (q.key i)).ports ↔
      eligible i (stem i (row i)) (row i) (bits x u.n R (stem i (row i)) i) := by
  have small:=geo.small _ (geo.subset hi)
  have y:=geo.head small on
  rw [pack,key]
  cases e : headKey (forgetKey w k) i with
  | none =>
    rw [e] at y
    change row i=0 at y
    have low:=geo.after.freeBound geo.even hi e
    have eq : splitKey u w k i=i/2:=by rw [splitKey,block,e]
    rw [y,stem,ite_eq_left rfl,eq,splitPool,ite_eq_left low]
    have m : ForestLine.mate (2*(i/2)) = 2*(i/2)+1:=by
      generalize i/2=y
      rw [ForestLine.mate,show 2*y/2=y by omega,show (2*y)%2=0 by omega]
    simp only [Desk.pairRoster,List.mem_singleton,m,eligible]
    constructor
    · intro h; exact ⟨by omega,.inl trivial⟩
    rintro ⟨e,_⟩
    omega
  | some j =>
    rw [e] at y
    change row i=1+bud w j at y
    obtain ⟨c,b⟩:=(appears geo.before geo.after geo.nd geo.top on).mp e
    have eq : splitKey u w k i=grand u + j:=(geo.after.blockAt geo.even hi).mpr e
    rw [show stem i (row i)=bud w j by unfold stem; split <;> omega,eq,splitPoolAt]
    change i∈routes j ↔ _
    have inList (m : i∈routes j) : i≠bud w j:=fun h=>
      Bool.false_ne_true ((geo.before.exclusive c.key).1.symm.trans (h ▸ (inner _ c _ m)))
    constructor
    · intro m
      refine ⟨inList m,.inr ?_⟩
      rw [bits,(cache _ c.key).2.2 _ small (inner _ c _ m),decide_eq_true m]
      rfl
    rintro ⟨ne,m⟩
    have hit:=(cabin_iff.mp b).resolve_right ne
    have k:=(m.resolve_left (by omega))
    rw [bits,(cache _ c.key).2.2 _ small hit] at k
    by_cases yes : i∈routes j
    · exact yes
    rw [decide_eq_false yes] at k
    contradiction

theorem wires (h : Station sc u s w) (mk : k∈w.cs)
    (pay : w.falling s.desk s.mark k=true)
    (hist : Backed sc u s w routes) (geo : Geometry u s.desk.shelf g₁ w k N row) :
    ∀j,Child w j k→∀l∈routes j,w.sets j l=true := by
  intro j c
  have y:=h.escrow.stalk c.key
  have z:=(geo.before.exclusive c.key).2
  have live : w.sets k (bud w j)=true:=by
    exact (geo.before.shared c.key mk c.ne).trans (c.below _ z)
  have addr:=((h.tagAll mk pay y.1).mp live).1
  have mark:=h.flag mk pay
  exact (hist _ c.key _ ((congrArg s.mark (y.2.1.symm.trans addr)).trans mark.1)
    (by rw [mark.2];decide)).1.inner

#print axioms wires
#print axioms flags
end Arm

end PortOwnerView

