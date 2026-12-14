import PortGrowthAim
/-! Explicit separation of temporary hands, permanent route slots, support masks and live phase data. -/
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

structure Placement (n R k : Nat) : Prop where
  pos : 64≤physical n
  pair : 2*k+1<physical n
  lower : R+312*physical n≤vault n R
  table : vault n R≤PortSeat.table n R
  below : PortSeat.table n R≤handle n R
  destinations : handle n R+physical n≤headMasks n R
  left : headMasks n R≤freshMask n R k
  right : freshMask n R k+physical n≤headMasks n R+physical n*physical n
  middle : headMasks n R+physical n*physical n≤depot n R
  beginRoute : depot n R≤freshStripe n R k
  endRoute : freshStripe n R k+physical n≤depot n R+physical n*physical n
  endZone : depot n R+physical n*physical n≤limit n R

theorem place (R : Nat) (p : 2*k+1<physical n) : Placement n R k := by
  have h : 0<n:=by unfold physical at p;omega
  have l:=PortGauge.Trim.Yard.Files.space (d:=0) h (Nat.zero_le _) R
  have big:=Nat.mul_le_mul_left (physical n) l.nonzero
  rw [Nat.mul_comm (physical n) 64] at big
  obtain ⟨_,a,b,c,d⟩:=span (R:=R) p
  refine ⟨l.nonzero,p,l.upper,?_,?_,?_,c,d,?_,a,b,?_⟩
  · unfold table;omega
  · unfold table handle;omega
  · unfold headMasks handle;omega
  · unfold headMasks depot;omega
  have r:=gap R h
  obtain ⟨_,q,e⟩:=fence R h
  unfold endBox at q
  unfold depot;omega

structure Trail (x y : Ctrl F P) (n R k : Nat) : Prop where
  same : ∀i,fixed i→i≠handle n R+(2*k+1)→
    i<freshMask n R k∨freshMask n R k+physical n≤i→
    i<freshStripe n R k∨freshStripe n R k+physical n≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Trail.before (f : Trail x y n R k) (p : 2*k+1<physical n)
    (i) (w : fixed i) (lo : i<handle n R) : y.index i=x.index i := by
  obtain ⟨_,_,_,_,_,a,b,_,c,d,_⟩:=place R p
  exact f.same i w (by omega) (by omega) (by omega)

theorem Trail.bank (f : Trail x y n R k) (p : 2*k+1<physical n)
    (i) (w : fixed i) (lo : i<vault n R) : y.index i=x.index i := by
  obtain ⟨_,_,_,a,b,_⟩:=place R p
  exact f.before p i w (by omega)

theorem Trail.protected (f : Trail x y n R k) (p : 2*k+1<physical n)
    (dim : n=u.n) (wide : 128≤header t) : Protected t u R x y := by
  subst n
  have pl:=place R p
  refine ⟨?_,fun i _=>congrFun f.field i,fun i _ _=>congrFun f.val i,f.res⟩
  intro i l _ e
  have h : fixed i:=by unfold fixed;omega
  obtain ⟨_,_,_,_,_,_,_,b,c,_,d,g⟩:=pl
  rcases e with l'|l'
  · exact f.bank p i h (by have:=(place R p).lower;omega)
  · exact f.same i h (by have:=(place R p).destinations;omega) (by omega) (by omega)

theorem Trail.locator (f : Trail x y n R k) (p : 2*k+1<physical n)
    (h : Locator x n R) : Locator y n R := by
  have hi:=(place R p).pos
  exact h.transport fun i l r=>f.before p i (by unfold table at l;unfold fixed;omega) r

theorem Trail.kept (p : 2*k+1<physical n)
    (s : Pushed x y n R k)
    (f : Stripe y z T U B (freshStripe n R k) (freshMask n R k) (2*k) (physical n)) :
    Trail x z n R k ∧ z.index (handle n R+(2*k+1))=freshStripe n R k := by
  have t : Trail x z n R k:=⟨fun i h ne e b=>
    (f.same _ (by unfold fixed at h;omega) b e).trans (s.same i h ne),f.field.trans s.field,
    f.val.trans s.val,f.res.trans s.res⟩
  have a:=place R p
  obtain ⟨lo,_,_,_,_,left,mid,_,endM,start,_⟩:=a
  exact ⟨t,(f.same _ (by unfold handle;omega) (by omega) (by omega)).trans s.put⟩
#print axioms place
#print axioms Trail.before
#print axioms Trail.bank
#print axioms Trail.protected
#print axioms Trail.locator
#print axioms Trail.kept

end PortGrowth
