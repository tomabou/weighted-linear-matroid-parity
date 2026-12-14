import PortWorldStrike

/-! One whole forward positive search. Inputs do not include sorted
lanes, cursor records, a projected-order axiom, or a supplied winner. -/
namespace PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}

open PortRefresh (task)
def seek (t : Table) := (PortLanePrefixSeal.program ;;ₚ PortRefresh.stage t) ;;ₚ fire t
def allowance (t : Table) (n reads : Nat) :=
  (330*physical n+6*(reads+1))*packet t n

theorem cost (prior : Request t price D x) :
    (28+(300*D.N*packet t D.u.n+1000*D.N))+fireFee prior ≤
      allowance t D.u.n (FiveScan.reads prior.task) := by
  have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  have n : 64≤D.N := by unfold Job.N; have := D.positive;omega
  unfold fireFee reserveFee PortScanMeta.fee
  change _≤(330*D.N+6*(FiveScan.reads prior.task+1))*packet t D.u.n
  rw [Nat.add_mul (330*D.N), Nat.add_mul (8*D.N), Nat.mul_assoc 300, Nat.mul_assoc 330,
    Nat.mul_assoc 8]
  omega

theorem seekRun (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (closed : Closed f.desk.s.g f.desk.shelf.M) :
    ∃ y e, Runs D.sc D.u (seek t) x y
      (allowance t D.u.n (FiveScan.reads (task D.u.n f.desk none))) ∧
      (FiveScan.run (task D.u.n f.desk none)).winner=some e ∧
      Hit f.desk D.u.n e y ∧
      Circuit t D.u R d S v s y r q xs archive D.sc A rs E f w z₀ ∧
      Plan t D.u R y r f.desk := by
  obtain ⟨e,won⟩ := PortRefresh.forced h plan closed
  obtain ⟨a,p,o,k⟩ := paintRun (u:=D.u) (sc:=D.sc) (x:=x) (R:=R) wide
  have pw := k.plan wide plan
  obtain ⟨b,trees,r₁,⟨c,m,l⟩,raw,circuit,panel⟩ :=
    PortRefresh.staged (k.circuit wide h) wide pw.words pw.prices none limit
  let prior := fromCircuit D circuit panel wide limit raw
  have gate : Padded prior b trees := formed D circuit panel wide limit raw
  obtain ⟨y,r₂,result,safe⟩ := fireRun gate wide (paintKept pw wide m l o) (e:=e) won
  exact ⟨y,e,((p.seq r₁).seq r₂).mono (cost prior),won,result,
    safe.circuit wide circuit,safe.plan wide panel⟩

#print axioms cost
#print axioms seekRun
end PortWorld
