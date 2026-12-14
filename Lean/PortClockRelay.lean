import PortClockPost
import PortZeroProgram

/-! Post-clock processing follows the original no-contact branch,
never the already-open one. The literal zero probe is executed and
charged even in the latter case. -/
namespace PortClockRelay
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart
open TensorBlocks (Table)
open StencilPort (header)
open RollKernel (Recipe)
open PortLaneColdLaunch (Init cursor middle)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk)
open PortResidual (period)
open PortSeedStage (threshold)
open PortLaunch.Records (base ptr)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z v : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}
open PortClockShift (Fired fire fireRun)
open PortLaneActual (task)

def site (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake done : Nat)
    (c : Cmd) (right : Program) := PortNativePC.codeSite (PortZeroPC.next a price wake)
      (fire a.tab ;;ₚ c) done ++ right

def rest (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake done : Nat)
    (c : Cmd) (right : Program) := PortZeroPC.prefixCode a price wake ++ site a price wake done c right

def effort (prior : PortRosterBootPC.Ready t price D z) (fee : Nat) :=
  D.N*packet t D.u.n+3+
    (if (axisDesk t D z).discover=none then
      (24*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n+fee+1 else 0)

structure Phase (prior : PortRosterBootPC.Ready t price D z) (trees : Trees)
    (y v : Ctrl F P) (wake done : Nat) (Q : Ctrl F P → Prop) : Prop where
  ready : Init (2*D.N) prior y trees
  zero : PortZero.answer y=((axisDesk t D z).discover).map (PortScanLift.edge (base t D))
  clock : (axisDesk t D z).discover=none → v.pc=done ∧ Q v
  immediate : ∀ i j,(axisDesk t D z).discover=some (i,j) →
    v=y ∧ v.pc=wake ∧ v.index 92=ptr (base t D) i ∧ v.index 42=ptr (base t D) j

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret wake done : Nat) (c : Cmd) (right gap tail : Program) (pc : x.pc=cursor a price)
    {fee : Nat} {Q : Ctrl F P → Prop}
    (install : ∀ {v e bs}, Fired prior e v bs →
      ∃ w,Runs D.sc D.u c v w fee ∧ Q (jump w done)) :
    ∃ (y v : Ctrl F P) (i : Nat), Segment (step (body a price reject ret (middle a price
      (rest a price wake done c right)) gap tail) D.sc D.u) x v i ∧
      i≤effort prior fee ∧ Phase prior trees y v wake done Q := by
  obtain ⟨y,i,raw,cap,init,q,loc⟩ := PortZeroPC.dispatchPC a h wide reject ret wake
    (site a price wake done c right) gap tail pc
  by_cases miss : (axisDesk a.tab D z).discover=none
  · have quiet : PortClockShift.Silent prior :=
      prior.toSorted.valid.closed prior.toSorted.noMeet miss
    obtain ⟨v,e,bs,r,f⟩ := fireRun init wide quiet
    obtain ⟨w,s,p⟩ := install f
    have found : y.pc=PortZeroPC.next a price wake := by simpa [miss] using! loc
    obtain ⟨j,real,bill⟩ := PortLaneColdPC.segment a price reject ret done
      (PortZeroPC.prefixCode a price wake) right gap tail (r.seq s) found
    have nextStep : Segment (step (body a price reject ret (middle a price
      (rest a price wake done c right)) gap tail) D.sc D.u) y (jump w done) j := by
      simpa only [rest,site,PortZeroPC.next,List.append_assoc] using! real
    refine ⟨y,jump w done,_,join raw nextStep,?_,init,q.found,fun _=>⟨rfl,p⟩,?_⟩
    · simp only [effort,miss,↓reduceIte];omega
    intro p r h
    rw [miss] at h
    contradiction
  have arrived : y.pc=wake := by simpa [miss] using! loc
  refine ⟨y,y,i,raw,?_,init,q.found,fun m=>(miss m).elim,?_⟩
  · simpa only [effort,miss,↓reduceIte,Nat.add_zero] using! cap
  exact fun i j e=>⟨rfl,arrived,q.contact e⟩

#print axioms run

end PortClockRelay
