import BoardChronicleRoute
import PortChartSignedFare
import PortScanTariff
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (View reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)
open PortController (step join program)
open PortSplitPC (chunk)
variable {fuse res v:Nat} {full start:Program}


open PortPrefix (spent diff)
open PortBill (cost rent)
open PortFuel (prices)
open PortChart.Exit.SignedSweep (outer)
variable {W:PortPrefix.Book F P}

def rate (t:Table) := 2*StencilShearLoop.factor t+600

theorem funded (t:Table) (hn:0<n) (ext:Extends V W)
    (step:V.log.outer.length<W.log.outer.length) :
    fuel t n+4 ≤ rate t*((diff (spent n W) (spent n V)).scan * width n) := by
  have nx : 64 ≤ physical n := by unfold physical;omega
  have p:=outer ext n step
  have meter:physical n≤(diff (spent n W) (spent n V)).scan:=by
    simp only [diff];omega
  have pos:=FiveBound.width_pos hn
  have cn:=StencilShearLoop.charged t 1 pos
  simp only [StencilShearLoop.count,StencilShearLoop.fee,StencilShearOne.bodyFee,Nat.one_mul] at cn
  have z := Nat.le_mul_of_pos_right (diff (spent n W) (spent n V)).scan pos
  have extra := Nat.le_mul_of_pos_right (StencilShearLoop.factor t)
    (show 0<(diff (spent n W) (spent n V)).scan by omega)
  have l:=Nat.mul_le_mul_right (width n) extra
  rw [Nat.mul_assoc] at l
  rw [fuel,fee,rate,Nat.add_mul,Nat.mul_assoc]
  omega

theorem credited {j₀ e₀ c:Nat} (t:Table) (hn:0<n) (ext:Extends V W)
    (step:V.log.outer.length<W.log.outer.length)
    (actual:j₀ ≤ fuel t n+4)
    (setup:e₀ ≤ k * ((diff (spent n W) (spent n V)).scan*width n))
    (high:k+rate t ≤ c) (deg R:Nat) :
    e₀+j₀ ≤ cost (diff (spent n W) (spent n V)) (prices n c deg R) := by
  have hi:k+rate t ≤ PortAdaptive.factor c deg n :=
    Nat.le_trans high (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have heap:=(Nat.le_trans actual (funded t hn ext step))
  have both:=Nat.add_le_add setup heap
  rw [←Nat.add_mul] at both
  rw [PortFuel.scale]
  refine Nat.le_trans both (Nat.mul_le_mul hi ?_)
  simp only [cost,PhaseMachine.Bill.price,rent]
  omega

#print axioms funded
#print axioms credited
end PortUnary
