import PortSeatRebound
import PortPackFinished
/-! Distinguish compact prefix slots and the reserved upper-half stripe of each physical odd bud. -/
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
variable {storage : Nat→Nat→List Nat}

def Owns (N b j : Nat) := 2*j<N ∨ ∃k,2*k+1=b ∧ k+j+1=N

def Held (x : Ctrl F P) (n R : Nat) (w : Books P) :=
  ∀k∈w.cs,∃j,j<physical n ∧ Owns (physical n) (bud w k) j ∧
    x.index (handle n R+bud w k)=depot n R+physical n*j

structure Locked (x : Ctrl F P) (n R : Nat) (w : Books P) (routes : Nat→List Nat) : Prop where
  content : Hooks x n R w routes
  holds : Held x n R w

theorem Locked.blank (empty : w.cs=[]) : Locked x n R w routes :=
  ⟨Hooks.blank empty,fun _ m=>False.elim (by rw [empty] at m;simp at m)⟩

theorem Locked.transfer (p : Locked x n R w routes) (buds : ∀k∈w.cs,bud w k<physical n)
    (eq : ∀i,handle n R≤i→i<handle n R+physical n→y.index i=x.index i)
    (keep : ∀i,depot n R≤i→i<depot n R+physical n*physical n→y.index i=x.index i) :
    Locked y n R w routes := by
  refine ⟨p.content.move buds eq keep,?_⟩
  intro k m
  have c:=buds _ m
  obtain ⟨i,l,h,a⟩:=p.holds _ m
  exact ⟨i,l,h,(eq _ (by omega) (by omega)).trans a⟩

theorem Held.vacant (m : Held x n R w) (next : 2*k+1<physical n) (mem : d∈w.cs)
    (ne : bud w d≠2*k+1) :
    let L:=depot n R+physical n*(physical n-1-k)
    let M:=x.index (handle n R+bud w d)
    M+physical n≤L ∨ L+physical n≤M := by
  obtain ⟨j,lt,e,a⟩:=m _ mem
  have even : physical n=64*n:=rfl
  have diff : j≠physical n-1-k:=by
    rcases e with e|⟨i,p,q⟩ <;>omega
  dsimp only
  rw [a]
  rcases Nat.lt_or_gt_of_ne diff with l|l
  · have m:=Nat.mul_le_mul_left (physical n) (show j+1≤physical n-1-k by omega)
    rw [Nat.mul_succ] at m;exact .inl (by omega)
  have m:=Nat.mul_le_mul_left (physical n) (show physical n-1-k+1≤j by omega)
  rw [Nat.mul_succ] at m;exact .inr (by omega)

theorem heldOnReopen (h : Driven true x y (handle n R) B (hookKeys w))
    (p : LinkedStripes x (physical n) (depot n R) B w.cs.length)
    (size : 2*w.cs.length≤physical n) :
    Held y n R w := by
  intro k m
  obtain ⟨i,lt,rfl⟩:=List.mem_iff_getElem.mp (List.mem_reverse.mpr m)
  have l : i<w.cs.length:=by simpa using! lt
  have E:=h.hit i (by rw [hookKeySize];exact l)
  simp only [hookKeys,List.getElem_map,fromCell,toCell,ite_true] at E
  exact ⟨i,by omega,.inl (by omega),E.trans (p i l)⟩

theorem publishLockedRun (m : Returned t u R p₀ h routes x y)
    (r : h.Restart sc u routes) (g : Near u.n R p₀)
    (legal : u.Legal) (region : Fenced t u R h.board p₀)
    (inner : x.index 5=width u.n) (ctrl : PortGauge.Trim.Words x (control t u.n) p₀)
    (small : 2*(h.board.old++h.board.new).length≤physical u.n) :
    ∃z,Runs sc u (register t true) y z (registerFee u.n) ∧
      Seated t u R p₀ h routes z ∧ Keep y z 10 43 (handle u.n R) (handle u.n R+physical u.n) ∧
      Held z u.n R (goods u h) := by
  have a:=m.pins g legal region inner ctrl
  have size : (goods u h).cs.length=(h.board.old++h.board.new).length:=by
    unfold goods accounts;rw [ledgerSize]
  have va : Vault sc u (compact u h routes).desk.shelf (goods u h):=
    (PortChart.Exit.Compact.ready r).force
  have endAt:=region.place.endAt
  have last:=region.place.last
  have keys:=hookKeySize (goods u h)
  have bound:=keyBounds va m.plan.bound
  obtain ⟨z,e,k⟩:=registerRun sc true m.plan.space m.plan.arena m.plan.size a.1 a.2 g
    (xs:=hookKeys (goods u h)) (by simp only [ite_true];omega) (by omega)
    (budNames m.faces) bound
    (fun _=>budNamesClean va (fun _ l=>List.mem_reverse.mp l)
      ((List.reverse_perm _).nodup_iff.mpr va.unique)) (by omega)
  obtain ⟨s,b⟩:=m.bound r g (by omega) k
  exact ⟨z,e,s,b,heldOnReopen k m.pointer (by omega)⟩
#print axioms Locked.blank
#print axioms Locked.transfer
#print axioms Held.vacant
#print axioms heldOnReopen
#print axioms publishLockedRun

end PortSeat
