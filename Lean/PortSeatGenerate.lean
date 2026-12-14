import PortSeatGenesis
/-! Construct all compact route masks in chronological order. The cost includes rewinding, inverse address synthesis and ordinary route gathering. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)

structure Shift (x y : Ctrl F P) (L H B E : Nat) : Prop where
  keep : ∀j,j<10 ∨ 43<j → j<L ∨ H≤j → j<B ∨ E≤j ∨ (j-B)%7≠1 → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Generated (x y : Ctrl F P) (n R : Nat) (p : Region) (w : Books P) (routes : Nat→List Nat) : Prop
    extends Shift x y (strips p.T (physical n)) p.T p.B p.E where
  pointer : ∀i<w.cs.length,y.index (p.B+7*i+1)=strips p.T (physical n)+physical n*i
  faces : Faces n R y w routes p.B w.cs.reverse

def generate (t : Table) := (begin t ;;ₚ prepare) ;;ₚ serial

def generateFee (n : Nat) := physical n*(physical n*41+118)+44

theorem Archive.generateRun (d : Archive t u R h p₀ a₀ b₀ routes x)
    (sc : Scalars P) (wide : 128≤header t) (pos : 0<u.n)
    (v : Vault sc u (rack h.board) (reserve h.board)) :
    ∃y,Runs sc u (generate t) x y (generateFee u.n) ∧
      Generated x y u.n R p₀ (ledger a₀ b₀ (reserve h.board)) (paths a₀ b₀ (nextRoutes h routes)) := by
  have near:=yards d.fence wide pos
  obtain ⟨z,r,c⟩:=d.activate sc near
  have bundle:=d.bundle near c v
  have ready:=planned a₀ b₀ routes v
  have high:=near.afterMasks
  have ea:=near.afterCards
  have eb:=near.afterRaw
  have e:=d.fence.place.endAt
  have first:=near.endStrips
  have last:=near.endScratch
  have ⟨l,rk,s⟩:=near.protect
  have len:=orderedSize h a₀ b₀
  have fit:=Nat.mul_le_mul_left (physical u.n) d.few
  have size : p₀.B+7*((itinerary h).map (alias a₀ b₀)).length=p₀.E := (congrArg
      (fun i=>p₀.B+7*i) len).trans e.symm
  obtain ⟨y,f,m,b⟩:=serialRun (vis:=fun _=>true) sc u c.pegs l rk (Nat.le_refl _)
    (by rw [len];omega) (by omega) (by omega) (by omega)
    near.aliasing size (by omega) bundle c.ready ready
  rw [aliasKeys] at b
  rw [len] at f m
  refine ⟨y,(r.seq f).mono ?_,⟨⟨?_,m.field.trans c.field,m.val.trans c.val,m.res.trans c.res⟩,?_,b⟩⟩
  · have bound:=Nat.mul_le_mul_right (physical u.n*31+41) d.few
    have sum : physical u.n*(physical u.n*10+77)+43+(physical u.n*(physical u.n*31+41)+1)=
        generateFee u.n := by unfold generateFee;simp only [Nat.mul_add,←Nat.mul_assoc];omega
    omega
  · intro j p g i
    rw [m.keep _ p (by omega) (by omega) (by omega) (by omega),c.keep _ p (by omega)]
  change ∀i<((h.board.old++h.board.new).reverse.map b₀.put).length, _
  rw [List.length_map,List.length_reverse]
  exact m.point
#print axioms Archive.generateRun

end PortSeat
