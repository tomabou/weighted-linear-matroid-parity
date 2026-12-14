import PortSeatSerial
import PortChartGaugeYardLog
import PortPackInk
/-! Read the immutable old route data and selector log at their concrete addresses. -/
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

def Order (x : Ctrl F P) (N O I U T J : Nat) (w : Books P) (routes : Nat→List Nat) :
    Nat → Nat → List (Nat×Option Nat) → Prop
  | _,_,[] => True
  | B,A,(k,r)::ks => Source x N O I U T B J A w routes k r ∧
      Order x N O I U T J w routes (B+7) (advanceLog B J A) ks

def History (x : Ctrl F P) (N L : Nat) (w : Books P) (routes : Nat→List Nat) :
    Nat → List Nat → Prop
  | _,[] => True
  | B,k::ks => 49≤x.index (B+1) ∧ x.index (B+1)+N≤L ∧
      (∀i<N,w.sets k i=true→x.index (x.index (B+1)+i)=(decide (i∈routes k)).toNat) ∧
      History x N L w routes (B+7) ks

theorem Order.weave (c : Order x N O I U T J (ledger a₀ b₀ w) routes B A
      (js.map (alias a₀ b₀)))
    (s : Stamped x N w a₀ b₀ B D R (js.map Prod.fst)) (high : E≤R) :
    Bundle x N O I U T J E (ledger a₀ b₀ w) routes B A (js.map (alias a₀ b₀)) := by
  induction js generalizing B A D R with
  | nil => trivial
  | cons e js ih =>
    obtain ⟨k,r⟩:=e
    have m:=s.1
    refine ⟨⟨c.1,m.key,m.top,m.donor,?_,?_⟩,ih c.2 s.2 (by omega)⟩
    · rw [m.ptr];exact high
    intro i b
    rw [m.ptr,m.bits i b]

theorem oldData (log : Logged h A x) (routes : Nat→List Nat) (mk : k∈h.board.old) :
    nextRoutes h routes k=routes k :=
  Gauge.Heritage.allOld (xs:=(reserve h.board).cs.reverse) _ _ (initialLog (rack h.board) routes)
    (log.old _ mk)

theorem aliasHistory (s : History x N O w routes B (k::xs)) (lt : B<J)
    (a b : Alias) (scope : ∀i,w.sets k i=true→i∈g.axes)
    (size : ∀i∈g.axes,i<N)
    (read : ∀i<N,x.index (I+i)=U+address N a g.axes i)
    {routes₁ : Nat→List Nat} (d : routes₁ k=routes k) :
    Source x N O I U T B J A (ledger a b w) (paths a b routes₁) (b.put k) none := by
  refine ⟨lt,s.1,s.2.1,?_⟩
  intro i l active
  have m : w.sets k (a.get i)=true:=by simpa only [ledger,b.decode] using! active
  have live:=scope _ m
  have small:=size _ live
  refine ⟨a.get i,small,?_,?_⟩
  · rw [read i l,address,ite_eq_left live]
  rw [s.2.2.1 _ small m,paths,b.decode,d]
  simp only [a.inverse]

#print axioms Order.weave
#print axioms oldData
#print axioms aliasHistory

end PortSeat
