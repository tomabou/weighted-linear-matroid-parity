import PortZeroDispatch
import PortLaneActualDeadline

/-! First physically selected event in one original controller.
The strict clock scanner is entered and charged only if no immediate
meeting or discovery was present. -/
namespace PortZeroPC
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

open PortLaneActual (task contact)
open PortLaneProofBill (orient)
open PortResidual (period)
open PortSeedStage (threshold)
open PortLaunch.Records (base ptr)

def strictCode (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake done : Nat)
    (right : Program) := PortNativePC.codeSite (next a price wake) (contact a.tab) done ++ right

def rest (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake done : Nat)
    (right : Program) := prefixCode a price wake ++ strictCode a price wake done right

def effort (prior : PortRosterBootPC.Ready t price D z) :=
  D.N*packet t D.u.n+3+
    (if (axisDesk t D z).discover=none then
      (8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n+1 else 0)

structure Strict (prior : PortRosterBootPC.Ready t price D z)
    (y v : Ctrl F P) (done : Nat) : Prop where
  pc : v.pc=done
  flag : v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1)
  exact : ∀ i, (FiveScan.run (task prior)).winner=some i →
    PortLaneWholeOutput.decoded v=orient (task prior) i ∧
    v.field 1=FiveScan.lookup (task prior) i ∧
    PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧
    128≤v.index 101 ∧ 128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
    PortScanArena.Protected t D.u (z.index 2) y v ∧
    (∀ j,128≤j → j<z.index 2 → v.index j=y.index j) ∧ v.index 87=y.index 87

structure First (prior : PortRosterBootPC.Ready t price D z) (trees : Trees)
    (y v : Ctrl F P) (wake done : Nat) : Prop where
  ready : Init (2*D.N) prior y trees
  zero : PortZero.answer y=((axisDesk t D z).discover).map (PortScanLift.edge (base t D))
  clock : (axisDesk t D z).discover=none → Strict prior y v done
  immediate : ∀ i j, (axisDesk t D z).discover=some (i,j) →
    v=y ∧ v.pc=wake ∧ v.index 92=ptr (base t D) i ∧ v.index 42=ptr (base t D) j

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret wake done : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ (y v : Ctrl F P) (i : Nat), Segment (step (body a price reject ret (middle a price
      (rest a price wake done right)) gap tail) D.sc D.u) x v i ∧
      i≤effort prior ∧ First prior trees y v wake done := by
  obtain ⟨y,i,l,c,init,q,dest⟩ := dispatchPC a h wide reject ret wake
    (strictCode a price wake done right) gap tail pc
  by_cases missing : (axisDesk a.tab D z).discover=none
  · simp only [missing,↓reduceIte] at dest
    obtain ⟨v,j,r,b,loc,flag,output⟩ := PortLaneActualDeadline.actualPC a init wide reject ret done
      (prefixCode a price wake) right gap tail dest
    have nextStep : Segment (step (body a price reject ret (middle a price
        (rest a price wake done right)) gap tail) D.sc D.u) y v j := by
      simpa only [rest,strictCode,next,List.append_assoc] using r
    refine ⟨y,v,_,join l nextStep,?_,init,q.found,fun _=>⟨loc,flag,output⟩,?_⟩
    · simp only [effort,missing,↓reduceIte];omega
    intro i j f;rw [missing] at f;contradiction
  simp only [missing,↓reduceIte] at dest
  refine ⟨y,y,i,l,?_,init,q.found,fun e=>False.elim (missing e),?_⟩
  · simp only [effort,missing,↓reduceIte,Nat.add_zero];exact c
  exact fun i j e=>⟨rfl,dest,q.contact e⟩

theorem first (a : Recipe .rect (2*k) (4*k+1)) (reject ret wake done : Nat) (right gap tail : Program)
    (ht : D.header=header a.tab) (wide : 128≤header a.tab) (hc : threshold a.tab≤c) (deg : Nat)
    (start : PortTracked.Start a.tab price D x) :
    ∃ (w y v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w) (trees : Trees) (steps : Nat),
      Segment (step (body a price reject ret (middle a price
        (rest a price wake done right)) gap tail) D.sc D.u) x v steps ∧
      steps≤period a c deg D.u.n+effort prior ∧ First prior trees y v wake done := by
  obtain ⟨w,z,prior,trees,i,walk,b,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (rest a price wake done right) gap tail ht wide hc deg start
  have init := relocate (jumped z (cursor a price)) initial wide
  obtain ⟨y,v,j,r,l,final⟩ := run a init wide reject ret wake done right gap tail rfl
  exact ⟨w,y,v,prior,trees,j+i,join walk r,by omega,final⟩

#print axioms run
#print axioms first
end PortZeroPC
