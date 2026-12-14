import PortSeatRecoverArchive
import PortRefreshRelocate
/-! Correct lookup by every compact bud, including every surviving field of its immutable route. -/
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
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
theorem Faces.entry (a : Faces n R x w routes B xs) (hi : i<xs.length) :
    Face n R x (B+7*i) w routes xs[i] := by
  induction xs generalizing i B with
  | nil=>simp at hi
  | cons k xs ih=>
    cases i with
    | zero=>simpa using! a.1
    | succ i=>
      rw [List.getElem_cons_succ,show B+7*(i+1)=B+7+7*i by omega]
      exact ih a.2 (by simpa using! hi)

theorem budNames (a : Faces n R x w routes B xs) :
    ∀i (hi : i<(xs.map (bud w)).length),x.index (B+6+7*i)=(xs.map (bud w))[i] := by
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map,show B+6+7*i=B+7*i+6 by omega]
  exact (a.entry hi).donor

theorem budNamesClean (a : Vault sc u g w) (sub : xs⊆w.cs) (nd : xs.Nodup) :
    (xs.map (bud w)).Nodup := by
  induction xs with
  | nil=>simp
  | cons k xs ih=>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    have small : xs⊆w.cs:=fun _ e=>sub (List.mem_cons_of_mem _ e)
    refine ⟨?_,ih small nd.2⟩
    intro z
    obtain ⟨l,m,e⟩:=List.mem_map.mp z
    exact nd.1 ((budUnique a (small m) (sub (by simp)) e) ▸ m)

def hookKeys (w : Books P) := w.cs.reverse.map (bud w)

theorem keyBounds (a : Vault sc u g w) (bound : ∀i∈g.axes,i<N) :
    ∀i∈hookKeys w,i<N := by
  intro i m
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp m
  exact bound _ (budAxis a (List.mem_reverse.mp mk))

theorem hookKeySize (w : Books P) : (hookKeys w).length=w.cs.length := by
  rw [hookKeys,List.length_map,List.length_reverse]

theorem boundHooks (h : Driven true x y (handle n R) B (hookKeys w))
    (p : LinkedStripes x (physical n) (depot n R) B w.cs.length)
    (c : Faces n R x w routes B w.cs.reverse)
    (a : Vault sc u g w) (b : ∀i∈g.axes,i<physical n)
    (lo : 128≤R) (pos : 0<n) (size : w.cs.length≤physical n) :
    Hooks y n R w routes := by
  have frame:=h.push (keyBounds a b)
  have gap:=hookBound (R:=R) pos
  have fresh : 49≤depot n R:=by unfold depot vault;omega
  intro k m
  obtain ⟨i,lt,rfl⟩:=List.mem_iff_getElem.mp (List.mem_reverse.mpr m)
  have j:=c.entry lt
  have l : i<w.cs.length:=by simpa using! lt
  have E:=h.hit i (by rw [hookKeySize];exact l)
  simp only [hookKeys,List.getElem_map,fromCell,toCell,ite_true] at E
  have start:=p i l
  have endAt:=Nat.mul_le_mul_left (physical n) (show i+1≤physical n by omega)
  rw [Nat.mul_succ] at endAt
  dsimp only
  rw [E,start]
  refine ⟨by omega,by omega,?_⟩
  intro q lt₁ set
  rw [frame.same _ (by omega) (by omega),←start]
  exact j.gate q lt₁ set
#print axioms Faces.entry
#print axioms budNames
#print axioms budNamesClean
#print axioms keyBounds
#print axioms hookKeySize
#print axioms boundHooks

end PortSeat
