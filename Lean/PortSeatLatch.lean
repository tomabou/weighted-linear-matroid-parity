import PortSeatHooks
/-! Stable hook lookup and rebinding at a single card, using only unary addressing. -/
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
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}

def pitch (put : Bool) : Nat := if put then 7 else 2
def send (put : Bool) : Nat := if put then 14 else 13
def recv (put : Bool) : Nat := if put then 13 else 14
def fromCell (put : Bool) (G d B : Nat) : Nat := if put then B+1 else G+d
def toCell (put : Bool) (G d B : Nat) : Nat := if put then G+d else B+1

structure Pin (x : Ctrl F P) (G B E D : Nat) : Prop where
  card : x.index 22=B
  stop : x.index 23=E
  bud : x.index 24=D
  hook : x.index 25=G

def loadPin := block [.mov 14 22,.inc 14,.get 12 24,.mov 13 25] ;;ₚ hop 13 12 1
def routePin (put : Bool) := block [.get 15 (send put),.save (recv put) 15]
def stridePin (put : Bool) := many 22 7 ;;ₚ many 24 (pitch put)
def latch (put : Bool) := (loadPin ;;ₚ routePin put) ;;ₚ stridePin put

theorem Pin.left (p : Pin x G B E D) (h : Untouched x y 11 15) : Pin y G B E D :=
  ⟨(h.same _ (by decide)).trans p.card,(h.same _ (by decide)).trans p.stop,
    (h.same _ (by decide)).trans p.bud,(h.same _ (by decide)).trans p.hook⟩

theorem loadPinRun (sc : Scalars P) (u : Input F P) (p : Pin x G B E D)
    (lo : 49≤D) (key : x.index D=d) :
    ∃y,Runs sc u loadPin x y (d*4+6) ∧ Untouched x y 11 15 ∧
      y.index 13=G+d ∧ y.index 14=B+1 := by
  let m:=after sc x [.mov 14 22,.inc 14,.get 12 24,.mov 13 25]
  have a : Runs sc u (block [.mov 14 22,.inc 14,.get 12 24,.mov 13 25]) x m 4:=straight sc u x _
  have b:=hopRun sc u m 13 12 1 (by decide) (by decide) (by decide)
  have label : m.index 12=d:=by
    change (setI (setI x 14 (x.index 22)) 14 (x.index 22+1)).index (x.index 24)=_
    rw [p.bud,set_ne _ _ (by omega),set_ne _ _ (by omega),key]
  rw [label] at b
  refine ⟨_,(a.seq b).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro j l
    simp only [jumped,m,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change x.index 25+d*1=_
    rw [p.hook,Nat.mul_one]
  change x.index 22+1=_
  rw [p.card]

theorem routePinRun (sc : Scalars P) (u : Input F P) (way : Bool)
    (p : x.index 13=G+d) (q : x.index 14=B+1) :
    ∃y,Runs sc u (routePin way) x y 2 ∧
      Keep x y 15 15 (toCell way G d B) (toCell way G d B+1) ∧
      y.index (toCell way G d B)=x.index (fromCell way G d B) := by
  have read : x.index (send way)=fromCell way G d B:=by cases way <;> first | exact p | exact q
  have wrote : x.index (recv way)=toCell way G d B:=by cases way <;> first | exact p | exact q
  have diff : recv way≠15:=by cases way <;>decide
  let v:=setI x 15 (x.index (fromCell way G d B))
  let y:=setI v (toCell way G d B) (x.index (fromCell way G d B))
  have k:=straight sc u x [.get 15 (send way),.save (recv way) 15]
  simp only [after,act,read,set_eq,set_ne _ _ diff,wrote] at k
  refine ⟨y,k,⟨?_,rfl,rfl,rfl⟩,set_eq _ _ _⟩
  intro i f g
  unfold y v
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

structure Click (way : Bool) (x y : Ctrl F P) (G d B : Nat) : Prop where
  keep : ∀i,i<11 ∨ 24<i → i≠toCell way G d B → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  hit : y.index (toCell way G d B)=x.index (fromCell way G d B)

theorem latchRun (sc : Scalars P) (u : Input F P) (way : Bool)
    (p : Pin x G B E D) (key : x.index D=d) (lo : 49≤G) (m : G+d<B) (l : 49≤D) :
    ∃y,Runs sc u (latch way) x y (d*4+22) ∧ Click way x y G d B ∧
      Pin y G (B+7) E (D+pitch way) := by
  obtain ⟨v,a,f,t,k⟩:=loadPinRun sc u p l key
  obtain ⟨z,b,r,g⟩:=routePinRun sc u way t k
  let w' :=setI z 22 (z.index 22+7)
  let y:=setI w' 24 (w'.index 24+pitch way)
  have h:=manyRun sc u z 22 7
  have j:=manyRun sc u w' 24 (pitch way)
  have sup : 49≤toCell way G d B:=by unfold toCell;split <;>omega
  have sup' : 49≤fromCell way G d B:=by unfold fromCell;split <;>omega
  have kept (i : Nat) (e : i≠22) (s : i≠24) : y.index i=z.index i := by
    unfold y w';rw [set_ne _ _ s,set_ne _ _ e]
  have same (i : Nat) (l : 22≤i∧i≤25) : z.index i=x.index i:=
    (r.same _ (by omega) (by omega)).trans (f.same _ (by omega))
  have le : pitch way≤7:=by cases way <;>decide
  refine ⟨y,((a.seq b).seq (h.seq j)).mono (by omega),⟨?_,r.field.trans f.field,
    r.val.trans f.val,r.res.trans f.res,?_⟩,?_,?_,?_,?_⟩
  · intro i l' m'
    rw [kept _ (by omega) (by omega),r.same _ (by omega) (by omega),f.same _ (by omega)]
  · rw [kept _ (by omega) (by omega),g,f.same _ (by omega)]
  · change z.index 22+7=_;rw [same _ (by decide),p.card]
  · rw [kept _ (by decide) (by decide),same _ (by decide),p.stop]
  · change z.index 24+pitch way=_;rw [same _ (by decide),p.bud]
  rw [kept _ (by decide) (by decide),same _ (by decide),p.hook]
#print axioms Pin.left
#print axioms loadPinRun
#print axioms routePinRun
#print axioms latchRun

end PortSeat
