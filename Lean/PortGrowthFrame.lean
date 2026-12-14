import PortGrowthRecord
/-! Persistent high state across the placed press. The only changed cells are
the selected owner hook and two disjoint fresh stripes; high prices are unchanged. -/
namespace PortGrowth
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit (Books Vault OpenPhase area)
open PortChart.Exit.Reopen (bud tip)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner Marked)
open PortSeat (Locator Locked Hooks Held Owns ownerIndex handle depot table freshMask freshStripe headMasks)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {c : Cutout} {w : Books P} {routes : Nat→List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
open PortChart.Exit.Reopen.Gauge.Stack (birth extend retained)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortFreshBank (Stored)
open PortGauge.Trim.Yard.Files (rootCell)
open PortScanArena (limit Protected)
open PortGauge.Trim.Yard (roof gap fence endBox)

structure Steady (x y : Ctrl F P) (n R : Nat) : Prop where
  same : ∀i,R+296*physical n≤i→i<limit n R→y.index i=x.index i
  val : ∀i,R+296*physical n≤i→y.value i=x.value i

structure Shift (x y : Ctrl F P) (n R k : Nat) : Prop where
  same : ∀i,R+296*physical n≤i→i<limit n R→i≠handle n R+(2*k+1)→
    i<freshMask n R k∨freshMask n R k+physical n≤i→
    i<freshStripe n R k∨freshStripe n R k+physical n≤i→y.index i=x.index i
  val : ∀i,R+296*physical n≤i→y.value i=x.value i

theorem Steady.trans (f : Steady x y n R) (g : Steady y z n R) : Steady x z n R :=
  ⟨fun i l h=>(g.same i l h).trans (f.same i l h),fun i l=>(g.val i l).trans (f.val i l)⟩

theorem Steady.jump (f : Steady x y n R) (pc : Nat) : Steady x (jump y pc) n R := ⟨f.same,f.val⟩

theorem Trail.shift (h : Trail x y n R k) (p : 2*k+1<physical n) : Shift x y n R k :=
  ⟨fun i l _=>h.same _ (by have:=(place R p).pos;unfold fixed;omega),
   fun i _=>congrFun h.val i⟩

theorem Shift.thenDo (h : Shift x y n R k) (p : Steady y z n R) : Shift x z n R k :=
  ⟨fun i l b e a c=>(p.same i l b).trans (h.same i l b e a c),
    fun i l=>(p.val i l).trans (h.val i l)⟩

theorem Shift.after (h : Shift y z n R k) (p : Steady x y n R) : Shift x z n R k :=
  ⟨fun i l b e a c=>(h.same i l b e a c).trans (p.same i l b),
    fun i l=>(h.val i l).trans (p.val i l)⟩

theorem Shift.jump (h : Shift x y n R k) (pc : Nat) : Shift x (jump y pc) n R k :=
  ⟨h.same,h.val⟩

theorem Steady.registry (a : Steady x y n R) (p : 2*k+1<physical n)
    (r : Registry x (physical n) R (vault n R) d) :
    Registry y (physical n) R (vault n R) d := by
  obtain ⟨pos,_,lo,_,_,_,_,_,middle,_,_,hi⟩:=place R p
  unfold headMasks at middle
  exact ⟨(a.same _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans r.base,
    (a.same _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans r.endAt⟩

theorem Steady.locator (a : Steady x y n R) (p : 2*k+1<physical n) (r : Locator x n R) :
    Locator y n R := by
  obtain ⟨_,_,lo,t,_,dl,_,_,middle,_,_,hi⟩:=place R p
  exact r.transport fun i l h=>a.same i (by omega) (by omega)

theorem Steady.locked (a : Steady x y n R) (p : 2*k+1<physical n)
    (m : Locked x n R w routes) (b : ∀j∈w.cs,bud w j<physical n) : Locked y n R w routes := by
  obtain ⟨_,_,lo,t,bt,dl,_,_,mid,_,_,hi⟩:=place R p
  exact m.transfer b (fun i l h=>a.same i (by omega) (by omega))
    (fun i l h=>a.same i (by omega) (by omega))

structure Filed (x : Ctrl F P) (n R k : Nat) (a : Desk F P) (c : Cutout)
    (w : Books P) (routes : Nat→List Nat) : Prop where
  pair : 2*k+1<physical n
  locator : Locator x n R
  locked : Locked x n R (w.folder a c (2*k) (2*k+1)) (extend a w c routes)
  masks : ∀i,i<physical n→x.index (freshMask n R k+i)=
    ((w.folder a c (2*k) (2*k+1)).sets (Desk.spare w.cs) i).toNat
  bound : ∀j∈(w.folder a c (2*k) (2*k+1)).cs,
    bud (w.folder a c (2*k) (2*k+1)) j<physical n

theorem Filed.transfer (h : Filed x n R k a c w routes) (f : Steady x y n R) :
    Filed y n R k a c w routes := by
  have p:=h.pair
  obtain ⟨_,_,lo,t,bt,dl,l,r,mid,_,_,hi⟩:=place R p
  exact ⟨p,f.locator p h.locator,f.locked p h.locked h.bound,
    fun i b=>(f.same _ (by omega) (by omega)).trans (h.masks i b),h.bound⟩

theorem Filed.jump (h : Filed x n R k a c w routes) (pc : Nat) :
    Filed (jump x pc) n R k a c w routes := h.transfer ⟨fun _ _ _=>rfl,fun _ _=>rfl⟩
#print axioms Steady.trans
#print axioms Steady.jump
#print axioms Trail.shift
#print axioms Shift.thenDo
#print axioms Shift.after
#print axioms Shift.jump
#print axioms Steady.registry
#print axioms Steady.locator
#print axioms Steady.locked
#print axioms Filed.transfer
#print axioms Filed.jump

end PortGrowth
