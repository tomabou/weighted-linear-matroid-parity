import PortOwnerSwitch
import PortOwnerCold
import PortOwnerPop
/-! Linear indexed disclosure transaction on one physical registered cap descriptor, with disjoint phase and pivot storage. -/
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


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

open PortGauge.Trim.Yard.Files (Home priceAt)
open PortChart.Exit.Reopen (bud)
variable {f past : Nat→Nat} {add : Bool}

def carry (add : Bool) := prime ;;ₚ cursor add

theorem carryRun (sc : Scalars P) (u : Input F P) (add : Bool)
    (home : Home x n R V w f past) (mk : k∈w.cs) (hi : (w.link k).1<physical n)
    (addr : x.index 27=priceAt V f k) (sa : x.index 26=atlas V (physical n))
    (dim : x.index 1=physical n) (base : Base x (physical n) R V)
    (lo : 64≤physical n) (high : 49≤V) :
    ∃y,Runs sc u (carry add) x y (28*physical n) ∧ Edit x y add (physical n) V w k := by
  obtain ⟨l,_,m,r⟩:=home.interval mk
  have pos:=Nat.mul_le_mul_left (physical n) lo
  rw [Nat.mul_comm (physical n) 64] at pos
  obtain ⟨z,p,u₀,b⟩:=primeRun sc u dim addr sa base (home.data _ mk) hi (by omega) (by omega) high
  have t:=layer.high hi V
  obtain ⟨y,q,e⟩:=cursorRun sc u add b.row b.top b.mask b.cur b.tag b.zero b.stop
    (by omega) (by unfold layer;omega) (by unfold crowns;omega)
  refine ⟨y,(p.seq q).mono (by omega),?_,?_,?_,e.field.trans u₀.field,e.val.trans u₀.val,e.res.trans u₀.res⟩
  · intro i h low tall
    exact (e.keep _ ⟨by unfold core at h;omega,low,tall⟩).trans (u₀.keep _ h)
  · intro i h
    rw [e.row i h,u₀.keep _ (by unfold core;omega),u₀.keep _ (by unfold core layer;omega),
      u₀.keep _ (by unfold core crowns atlas;omega),(home.data _ mk).bits i h]
  intro i h
  rw [e.cap i h,u₀.keep _ (by unfold core;omega),u₀.keep _ (by unfold core layer;omega),
    u₀.keep _ (by unfold core crowns atlas;omega),(home.data _ mk).bits i h]

structure Relay (x y : Ctrl F P) (R V N : Nat) : Prop where
  keep : ∀i,i<10 ∨ 49≤i → ¬Fence N R V i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Relay.trans (p : Relay x y R V N) (q : Relay y z R V N) : Relay x z R V N :=
  ⟨fun i a b=>(q.keep i a b).trans (p.keep i a b),q.field.trans p.field,q.val.trans p.val,q.res.trans p.res⟩

theorem Relay.pure (p : Untouched x y 10 48) (R V N : Nat) : Relay x y R V N :=
  ⟨fun _ h _=>p.same _ (by omega),p.field,p.val,p.res⟩

theorem Span.relay (p : Span x y R V N) (lo : 2≤N) : Relay x y R V N := by
  have s:=Nat.mul_le_mul_left N lo
  refine ⟨?_,p.field,p.val,p.res⟩
  intro i hi h
  unfold Fence at h
  exact p.keep _ (by unfold stable atlas;omega)

theorem editRelay (p : Edit x y add N V w k) (lo : 2≤N)
    (hi : (w.link k).1<N) (R : Nat) : Relay x y R V N := by
  have s:=Nat.mul_le_mul_left N lo
  have a:=layer.high hi V
  refine ⟨?_,p.field,p.val,p.res⟩
  intro i l h
  unfold Fence at h
  unfold layer atlas at a
  exact p.keep _ (by unfold core;omega) (by unfold layer;omega) (by unfold crowns atlas;omega)

#print axioms carryRun
end Machine

end PortOwnerView

