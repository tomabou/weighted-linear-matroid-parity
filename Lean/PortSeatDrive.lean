import PortSeatHookSetup
/-! Bounded physical two-mode route binding transaction. -/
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
def stationPin (t : Table) (way : Bool) := (findHook t ;;ₚ readCard t) ;;ₚ alignPin way
def register (t : Table) (way : Bool) := stationPin t way ;;ₚ chain way
def registerFee (n : Nat) :=
  vaultFee n+physical n*67+25+(physical n*(physical n*4+24)+1)

theorem stationPinRun (sc : Scalars P) (way : Bool)
    (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (p : PortGauge.Trim.Words x (control t u.n) p₀) :
    ∃y,Runs sc u (stationPin t way) x y (vaultFee u.n+physical u.n*67+25) ∧
      Untouched x y 10 39 ∧ Pin y (handle u.n R) p₀.B
        (if way then p₀.E else p₀.J) (if way then p₀.B+6 else p₀.X+physical u.n+1) := by
  obtain ⟨v,a,b,d⟩:=findHookRun sc sp ar dim inner
  have low:=controlFloor t u.n
  have c:=PortGauge.Trim.held p (y:=v) (fun i m _=>b.same _ (by omega))
  obtain ⟨z,q,f,e,g⟩:=readCardRun sc u ((b.same _ (by decide)).trans dim) c d
  obtain ⟨y,k,r,j⟩:=alignPinRun sc u way
    ((f.same _ (by decide)).trans ((b.same _ (by decide)).trans dim)) e g
  refine ⟨y,((a.seq q).seq k).mono (by unfold PortGauge.Reroll.seekFee;omega),
    ⟨?_,r.field.trans (f.field.trans b.field),r.val.trans (f.val.trans b.val),
    r.res.trans (f.res.trans b.res)⟩,j⟩
  intro i h
  rw [r.same _ (by omega),f.same _ (by omega),b.same _ h]

structure Driven (way : Bool) (x y : Ctrl F P) (G B : Nat) (xs : List Nat) : Prop where
  keep : ∀j,j<10 ∨ 43<j → (∀i (hi : i<xs.length),j≠toCell way G xs[i] (B+7*i)) → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  hit : ∀i (hi : i<xs.length),y.index (toCell way G xs[i] (B+7*i))=
    x.index (fromCell way G xs[i] (B+7*i))

theorem Near.hook (pos : 0<n) (g : Near n R p₀) :
    R+560*physical n≤handle n R ∧ handle n R+physical n≤p₀.B := by
  have a:=g.free
  have b:=g.gap
  have c:=g.endStrips
  have d:=g.endScratch
  have e:=g.aliasing
  exact ⟨by unfold handle;omega,Nat.le_trans (hookBound pos) (by omega)⟩

theorem registerRun (sc : Scalars P) (way : Bool)
    (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (p : PortGauge.Trim.Words x (control t u.n) p₀) (g : Near u.n R p₀)
    (ends : p₀.B+7*xs.length=if way then p₀.E else p₀.J) (ordered : p₀.J≤p₀.E)
    (names : ∀i (hi : i<xs.length),
      x.index ((if way then p₀.B+6 else p₀.X+physical u.n+1)+pitch way*i)=xs[i])
    (bound : ∀d∈xs,d<physical u.n) (unique : way=true → xs.Nodup)
    (few : xs.length≤physical u.n) :
    ∃y,Runs sc u (register t way) x y (registerFee u.n) ∧
      Driven way x y (handle u.n R) p₀.B xs := by
  obtain ⟨v,a,f,q⟩:=stationPinRun sc way sp ar dim inner p
  have l:=g.low
  have e:=g.afterCards
  obtain ⟨r₁,r₂⟩:=g.hook (Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2)
  have sep : p₀.B≤p₀.E:=by split at ends <;>omega
  obtain ⟨y,j,b⟩:=chainRun sc u way q (by omega) r₂ ends
    (by split <;>omega)
    (fun i hi=>(f.same _ (by split <;>omega)).trans (names i hi)) bound unique
  refine ⟨y,(a.seq j).mono ?_,
    ⟨fun i w h=>(b.keep i (by omega) h).trans (f.same _ (by omega)),b.field.trans f.field,
      b.val.trans f.val,b.res.trans f.res,?_⟩⟩
  · have:=Nat.mul_le_mul_right (physical u.n*4+24) few
    unfold registerFee;omega
  intro i hi
  rw [b.hit i hi,f.same _ (by unfold fromCell;split <;>omega)]

theorem Driven.pull (h : Driven false x y G B xs) (endAt : B+7*xs.length=E) :
    Shift x y G G B E := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro i l _ a
  exact h.keep _ l (fun j hj=>by change i≠B+7*j+1;omega)

theorem Driven.push (h : Driven true x y G B xs) (bound : ∀d∈xs,d<N) :
    Keep x y 10 43 G (G+N) := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro j l m
  apply h.keep j l
  intro i hi
  change j≠G+xs[i]
  have b:=bound xs[i] (List.getElem_mem hi)
  omega
#print axioms stationPinRun
#print axioms Near.hook
#print axioms registerRun
#print axioms Driven.pull
#print axioms Driven.push

end PortSeat
