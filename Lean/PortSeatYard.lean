import PortSeatPrism
import PortSeatOrdersLog
/-! A single paid yard suffices for chronological stripe construction and for its persistent copy. -/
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

def depot (n R : Nat) := vault n R+3*(physical n*physical n)

structure Near (n R : Nat) (p : Region) : Prop where
  low : 128≤R
  free : R+560*physical n≤vault n R
  gap : depot n R+physical n*physical n≤strips p.T (physical n)
  endStrips : strips p.T (physical n)+physical n*physical n=scratch p.T (physical n)
  endScratch : scratch p.T (physical n)+3*physical n≤p.T
  aliasing : p.T+2*physical n≤p.B
  afterCards : p.E≤p.X
  afterRaw : p.X+physical n≤p.R
  afterMasks : p.R≤p.A

theorem yards (f : Fenced t u R h.board p₀) (wide : 128≤header t) (pos : 0<u.n) :
    Near u.n R p₀ := by
  have l:=f.low
  rw [PortGauge.Reroll.controlEq] at l
  have a:=f.copies 0 0 (by omega) (Nat.zero_le _)
  unfold PortGauge.Trim.Yard.used at a
  obtain ⟨q,j⟩:=f.routeSpace
  have p : 3≤physical u.n:=by unfold physical;omega
  have e:=Nat.mul_le_mul_right (physical u.n) p
  refine ⟨by omega,by omega,?_,?_,?_,f.place.maps,f.place.axes,f.bands.1,f.place.endBound⟩
  · unfold depot strips;omega
  · unfold strips scratch;omega
  unfold scratch;omega

theorem Near.protect (p : Near n R p₀) :
    49≤strips p₀.T (physical n) ∧ R+281*physical n≤strips p₀.T (physical n) ∧
    strips p₀.T (physical n)≤scratch p₀.T (physical n) := by
  have u₁:=p.free
  have u₂:=p.gap
  have u₃:=p.endStrips
  have u₄:=p.low
  unfold depot at u₂
  omega

structure Scaffold (x y : Ctrl F P) (U T : Nat) : Prop where
  keep : ∀j,j<10 ∨ 43<j→j<U ∨ T≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem History.move (p : History x N L w routes B xs)
    (f : Scaffold x y U T) (l : 49≤L) (m : L≤U) (q : U≤T) (r : T≤B) :
    History y N L w routes B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨a,b,c,v⟩:=p
    have j:=f.keep (B+1) (by omega) (by omega)
    refine ⟨by omega,by omega,?_,ih v (by omega)⟩
    intro i h s
    rw [j,f.keep _ (by omega) (by omega),c i h s]

theorem hotMappings (p : Mappings x N T a₀ xs) (f : Scaffold x y U T) (lo : 49≤T) :
    Mappings y N T a₀ xs :=
  ⟨fun _ m=>(f.keep _ (by omega) (by omega)).trans (p.direct _ m),
    fun _ m=>(f.keep _ (by omega) (by omega)).trans (p.back _ m)⟩

theorem readBound (p : Mappings x N T a₀ xs) (d : ∀i∈xs,i<N) :
    ∀i<N,x.index (T+N+i)≤N := by
  intro i hi
  rw [p.back i hi,address]
  split
  · exact Nat.le_of_lt (d _ (by assumption))
  exact Nat.le_refl _

theorem aliasKeys (h : Harvest F P) (a b : Alias) :
    ((itinerary h).map (alias a b)).map Prod.fst=(ledger a b (reserve h.board)).cs.reverse := by
  change _=((reserve h.board).cs.map b.put).reverse
  rw [←List.map_reverse,←itineraryKeys,List.map_map,List.map_map]
  rfl

theorem orderedSize (h : Harvest F P) (a b : Alias) :
    ((itinerary h).map (alias a b)).length=(h.board.old++h.board.new).length := by
  rw [←List.length_map (f:=Prod.fst),aliasKeys,List.length_reverse]
  change ((h.board.old++h.board.new).reverse.map b.put).length=_
  rw [List.length_map,List.length_reverse]

#print axioms yards
#print axioms Near.protect
#print axioms History.move
#print axioms hotMappings
#print axioms readBound
#print axioms aliasKeys
#print axioms orderedSize

end PortSeat
