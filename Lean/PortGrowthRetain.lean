import PortGrowthLabels
import PortChartExposureBorn
/-! Protect all live immutable birth histories under a normal extension.
Fresh high stripes are indexed by the actual dummy pair, never by the live count. -/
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
open PortChart.Exit (widen)
open PortChart.Exit.Reopen.Gauge (bornData)

theorem span (p : 2*k+1<physical n) :
    ownerIndex (physical n) k<physical n ∧
    depot n R≤freshStripe n R k ∧
    freshStripe n R k+physical n≤depot n R+physical n*physical n ∧
    headMasks n R≤freshMask n R k ∧
    freshMask n R k+physical n≤headMasks n R+physical n*physical n := by
  have h : ownerIndex (physical n) k<physical n:=by unfold ownerIndex;omega
  have m:=Nat.mul_le_mul_left (physical n) h
  rw [Nat.mul_succ] at m
  unfold freshMask freshStripe
  omega

theorem donor (e : a.shelf.D=w.ds.map Prod.fst ∧ a.shelf.E=w.ds.map Prod.snd)
    (p : i∈w.cs) : bud w i∈a.shelf.axes := by
  have m : w.link i∈w.ds:=List.mem_map_of_mem p
  have one : (w.link i).1∈a.shelf.D:=by rw [e.1];exact List.mem_map_of_mem m
  have two : (w.link i).2∈a.shelf.E:=by rw [e.2];exact List.mem_map_of_mem m
  unfold bud
  split
  · exact List.mem_append_right _ (List.mem_append_right _ two)
  exact List.mem_append_left _ (List.mem_append_right _ one)

theorem previous (st : a.s.before c=some r) (m : i∈w.cs) :
    (w.folder a c (2*k) (2*k+1)).sets i=w.sets i ∧
    bud (w.folder a c (2*k) (2*k+1)) i=bud w i := by
  have ne:=Nat.ne_of_lt (Desk.spareGt m)
  simp [bud,Books.folder,st,Books.attach,widen,ne]

structure Archive (x y : Ctrl F P) (n R k : Nat) (a : Desk F P) (c : Cutout) : Prop where
  put : y.index (handle n R+(2*k+1))=freshStripe n R k
  other : ∀i,i<physical n→i≠2*k+1→y.index (handle n R+i)=x.index (handle n R+i)
  old : ∀j,depot n R≤j→j<depot n R+physical n*physical n→
    j<freshStripe n R k∨freshStripe n R k+physical n≤j→y.index j=x.index j
  masks : ∀i,i<physical n→y.index (freshMask n R k+i)=(area a c (2*k) i).toNat
  data : ∀i,i<physical n→area a c (2*k) i=true→
    y.index (freshStripe n R k+i)=(decide (i∈birth a c)).toNat

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem Archive.carry (h : Archive x y n R k a c) (lock : Locked x n R w routes)
    (p : 2*k+1<physical n) (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (st : a.s.before c=some r) (bound : ∀i∈a.shelf.axes,i<physical n)
    (e : a.shelf.D=w.ds.map Prod.fst ∧ a.shelf.E=w.ds.map Prod.snd) :
    Locked y n R (w.folder a c (2*k) (2*k+1)) (extend a w c routes) := by
  let v:=w.folder a c (2*k) (2*k+1)
  have cs : v.cs=Desk.spare w.cs::w.cs:=by simp [v,Books.folder,st,Books.attach]
  obtain ⟨ab,bb⟩:=bornData (w:=w) fresh st
  have free (i) (l : i∈w.cs) : bud w i≠2*k+1:=(Shelf.freed fresh (donor e l)).2
  have kept (i) (l : i∈w.cs) : y.index (handle n R+bud v i)=x.index (handle n R+bud w i):=by
    rw [(previous (k:=k) st l).2,h.other _ (bound _ (donor e l)) (free _ l)]
  have newHook : y.index (handle n R+bud v (Desk.spare w.cs))=freshStripe n R k:=by
    rw [bb,h.put]
  obtain ⟨ran,lo,hi,_⟩:=span (R:=R) p
  constructor
  · intro i l
    rw [cs,List.mem_cons] at l
    dsimp only
    rcases l with rfl|l
    · rw [newHook,ab]
      refine ⟨lo,hi,?_⟩
      simpa only [extend,ite_true] using! h.data
    rw [kept i l,(previous (k:=k) st l).1,retained l]
    obtain ⟨lo',hi',q⟩:=lock.content i l
    have vacant := lock.holds.vacant p l (free i l)
    change x.index (handle n R+bud w i)+physical n≤freshStripe n R k ∨
      freshStripe n R k+physical n≤x.index (handle n R+bud w i) at vacant
    exact ⟨lo',hi',fun j lj reg=>(h.old _ (by omega) (by omega) (by omega)).trans (q j lj reg)⟩
  intro i l
  rw [cs,List.mem_cons] at l
  rcases l with rfl|l
  · rw [bb]
    exact ⟨_,ran,.inr ⟨k,rfl,by unfold ownerIndex;omega⟩,h.put⟩
  rw [(previous (k:=k) st l).2,h.other _ (bound _ (donor e l)) (free _ l)]
  exact lock.holds i l
#print axioms span
#print axioms donor
#print axioms previous
#print axioms Archive.carry

end PortGrowth
