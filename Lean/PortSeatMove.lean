import PortSeatGenerate
import PortChartGaugeYardVault
/-! A single fully resident route stripe is copied to durable storage and its sole pointer is rebound. -/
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

structure Cursor (x : Ctrl F P) (N B E D : Nat) : Prop where
  dim : x.index 1=N
  card : x.index 22=B
  last : x.index 24=E
  dst : x.index 30=D

theorem Cursor.next (c : Cursor x N B E D)
    (keep : ∀i,i=1 ∨ i=22 ∨ i=24 ∨ i=30 → y.index i=x.index i) : Cursor y N B E D :=
  ⟨(keep _ (by decide)).trans c.dim,(keep _ (by decide)).trans c.card,
    (keep _ (by decide)).trans c.last,(keep _ (by decide)).trans c.dst⟩

theorem Cursor.all (c : Cursor x N B E D) :
    Pegs x N B (x.index 23) E (x.index 25) (x.index 26) (x.index 27) (x.index 28) (x.index 29) D :=
  ⟨c.dim,c.card,rfl,c.last,rfl,rfl,rfl,rfl,rfl,c.dst⟩

def moveHead := block [.mov 12 22,.inc 12,.get 12 12,.mov 13 30,.mov 15 1,.lit 16 0]
def moveBytes := moveHead ;;ₚ PortAtlas.copy
def moveTail := (block [.mov 38 30] ;;ₚ hop 38 1 1) ;;ₚ closeCard
def oneRoute := moveBytes ;;ₚ moveTail

structure PatchOne (x y : Ctrl F P) (N B D : Nat) : Prop where
  keep : ∀i,i<10 ∨ 43<i→i<D ∨ D+N≤i→i≠B+1→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  pointer : y.index (B+1)=D
  copied : ∀i<N,y.index (D+i)=x.index (x.index (B+1)+i)

theorem moveBytesRun (sc : Scalars P) (u : Input F P) (c : Cursor x N B E D)
    (lo : 49≤D) (sep : D+N≤x.index (B+1)) (above : D+N≤B) :
    ∃y,Runs sc u moveBytes x y (N*7+7) ∧ PortAtlas.Copied x y (x.index (B+1)) D N ∧ Cursor y N B E D := by
  let m:=after sc x [.mov 12 22,.inc 12,.get 12 12,.mov 13 30,.mov 15 1,.lit 16 0]
  have p : Runs sc u moveHead x m 6:=straight sc u x _
  have same (j : Nat) (l : j<10 ∨ 21<j) : m.index j=x.index j := by
    simp only [m,after,act];repeat rw [set_ne _ _ (by omega)]
  have src : m.index 12=x.index (B+1) := by
    change (setI (setI x 12 (x.index 22)) 12 (x.index 22+1)).index (x.index 22+1)=_
    rw [c.card,set_ne _ _ (by omega),set_ne _ _ (by omega)]
  obtain ⟨y,q,d⟩:=PortAtlas.transfer sc u src (show m.index 13=D from c.dst)
    (show m.index 15=N from c.dim) rfl (by omega) (by omega) (.inr sep)
  have e : PortAtlas.Copied x y (x.index (B+1)) D N:=
    ⟨fun _ m h=>(d.keep _ m h).trans (same _ m),
      fun _ h=>(d.wrote _ h).trans (same _ (by omega)),d.field,d.val,d.res⟩
  exact ⟨y,(p.seq q).mono (by omega),e,c.next (fun _ l=>e.keep _ (by omega) (by omega))⟩

theorem moveTailRun (sc : Scalars P) (u : Input F P) (c : Cursor x N B E D) (lo : 49≤B) :
    ∃y,Runs sc u moveTail x y (N*4+17) ∧ Keep x y 11 38 (B+1) (B+2) ∧
      Cursor y N (B+7) E (D+N) ∧ y.index (B+1)=D := by
  let b:=setI x 38 (x.index 30)
  have p : Runs sc u (block [.mov 38 30]) x b 1:=straight sc u x _
  have q:=hopRun sc u b 38 1 1 (by decide) (by decide) (by decide)
  rw [show b.index 1=N from c.dim] at q
  let z:=jumped b 38 1 N
  have same (j : Nat) (l : j≠11) (h : j≠38) : z.index j=x.index j := by
    unfold z jumped b;rw [set_ne _ _ l,set_ne _ _ h,set_ne _ _ h]
  have key : z.index 38=D+N:=by change x.index 30+N*1=_;rw [c.dst,Nat.mul_one]
  have prev:=c.next (y:=z) (fun _ l=>same _ (by omega) (by omega))
  obtain ⟨y,g,f,m,d⟩:=closeRun sc u prev.all lo key
  exact ⟨y,((p.seq q).seq g).mono (by omega),
    ⟨fun _ l e=>(f.same _ (by omega) e).trans (same _ (by omega) (by omega)),f.field,f.val,f.res⟩,
    ⟨m.dim,m.card,m.endCard,m.post⟩,d⟩

theorem oneRouteRun (sc : Scalars P) (u : Input F P) (c : Cursor x N B E D)
    (lo : 49≤D) (sep : D+N≤x.index (B+1)) (above : D+N≤B) :
    ∃y,Runs sc u oneRoute x y (N*11+24) ∧ PatchOne x y N B D ∧ Cursor y N (B+7) E (D+N) := by
  obtain ⟨v,p,f,h⟩:=moveBytesRun sc u c lo sep above
  obtain ⟨y,q,m,k,d⟩:=moveTailRun sc u h (by omega)
  exact ⟨y,(p.seq q).mono (by omega),⟨fun _ l a b=>(m.same _ (by omega) (by omega)).trans
    (f.keep _ (by omega) a),m.field.trans f.field,m.val.trans f.val,m.res.trans f.res,d,
    fun _ l=>(m.same _ (by omega) (by omega)).trans (f.wrote _ l)⟩,k⟩
#print axioms Cursor.next
#print axioms Cursor.all
#print axioms moveBytesRun
#print axioms moveTailRun
#print axioms oneRouteRun

end PortSeat
