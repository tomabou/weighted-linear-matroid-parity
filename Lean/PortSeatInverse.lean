import PortSeatDecode
/-! Build one inverse-site address per live label and initialize the chronological visibility map. The quadratic-time preprocessing is used only once per completed augmentation. -/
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

def preload := block [.mov 13 28,.mov 14 29,.lit 15 0,.lit 16 1]
def pickUp := block [.get 17 12,.mov 18 27] ;;ₚ hop 18 17 1
def twinSave := block [.save 13 18,.save 14 16]
def walkBy := block [.inc 12,.inc 13,.inc 14,.inc 15]
def install := pickUp ;;ₚ (twinSave ;;ₚ walkBy)
def prepare := preload ;;ₚ loop (.le 1 15) install

structure Rolling (x : Ctrl F P) (U I V W i : Nat) : Prop where
  load : x.index 12=W+i
  lookup : x.index 13=I+i
  live : x.index 14=V+i
  spot : x.index 15=i
  one : x.index 16=1
  base : x.index 27=U

structure Scatter (x y : Ctrl F P) (I V i : Nat) : Prop where
  keep : ∀j,j<11 ∨ 18<j→j≠I+i→j≠V+i→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem getRun (sc : Scalars P) (u : Input F P) (p : Rolling x U I V W i)
    (k : x.index (W+i)=l) :
    ∃y,Runs sc u pickUp x y (l*4+4) ∧ Untouched x y 11 18 ∧
      Rolling y U I V W i ∧ y.index 18=U+l := by
  let v:=after sc x [.get 17 12,.mov 18 27]
  let y:=jumped v 18 1 l
  have a : Runs sc u (block [.get 17 12,.mov 18 27]) x v 2:=straight sc u x _
  have b:=hopRun sc u v 18 17 1 (by decide) (by decide) (by decide)
  have d : v.index 17=l := by change x.index (x.index 12)=l;rw [p.load,k]
  rw [d] at b
  refine ⟨y,(a.seq b).mono (by omega),⟨?_,rfl,rfl,rfl⟩,⟨p.load,p.lookup,p.live,p.spot,p.one,p.base⟩,?_⟩
  · intro j e
    simp only [y,jumped,v,after,act];repeat rw [set_ne _ _ (by omega)]
  change x.index 27+l*1=_
  rw [p.base,Nat.mul_one]

theorem saveRun (sc : Scalars P) (u : Input F P) (p : Rolling x U I V W i)
    (lo : 49≤I) (mid : I+i<V) :
    ∃y,Runs sc u (twinSave ;;ₚ walkBy) x y 6 ∧ Scatter x y I V i ∧
      Rolling y U I V W (i+1) ∧ y.index (I+i)=x.index 18 ∧ y.index (V+i)=1 := by
  let b:=setI (setI x (I+i) (x.index 18)) (V+i) 1
  have g : Runs sc u twinSave x b 2 := by
    have e:=straight sc u x [.save 13 18,.save 14 16]
    simp only [after,act,p.lookup] at e
    rw [set_ne _ _ (show 14≠I+i by omega),set_ne _ _ (show 16≠I+i by omega),p.live,p.one] at e
    exact e
  let y:=after sc b [.inc 12,.inc 13,.inc 14,.inc 15]
  have v : Runs sc u walkBy b y 4:=straight sc u b _
  have q (j : Nat) (e : j<12 ∨ 15<j) : y.index j=b.index j := by
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  have same (j : Nat) (m : j≠I+i) (h : j≠V+i) : b.index j=x.index j := by
    unfold b;rw [set_ne _ _ h,set_ne _ _ m]
  have on (j : Nat) (l : j<49) :=same j (by omega) (by omega)
  refine ⟨y,g.seq v,⟨fun _ e a d=>(q _ (by omega)).trans (same _ a d),rfl,rfl,rfl⟩,
    ⟨?_,?_,?_,?_,(q _ (by decide)).trans ((on _ (by decide)).trans p.one),
      (q _ (by decide)).trans ((on _ (by decide)).trans p.base)⟩,?_,?_⟩
  · change b.index 12+1=_;rw [on _ (by decide),p.load];omega
  · change b.index 13+1=_;rw [on _ (by decide),p.lookup];omega
  · change b.index 14+1=_;rw [on _ (by decide),p.live];omega
  · change b.index 15+1=_;rw [on _ (by decide),p.spot]
  · rw [q _ (by omega)];unfold b;rw [set_ne _ _ (by omega),set_eq]
  rw [q _ (by omega)];unfold b;rw [set_eq]

theorem installRun (sc : Scalars P) (u : Input F P) (p : Rolling x U I V W i)
    (lo : 49≤I) (mid : I+i<V) (k : x.index (W+i)≤N) :
    ∃y,Runs sc u install x y (N*4+10) ∧ Scatter x y I V i ∧
      Rolling y U I V W (i+1) ∧ y.index (I+i)=U+x.index (W+i) ∧ y.index (V+i)=1 := by
  obtain ⟨v,a,b,c,d⟩:=getRun sc u p rfl
  obtain ⟨y,f,g,l,m,h⟩:=saveRun sc u c lo mid
  refine ⟨y,?_,⟨fun _ e t z=>(g.keep _ e t z).trans (b.same _ e),g.field.trans b.field,
    g.val.trans b.val,g.res.trans b.res⟩,l,m.trans d,h⟩
  exact (a.seq f).mono (by omega)
#print axioms getRun
#print axioms saveRun
#print axioms installRun

end PortSeat
