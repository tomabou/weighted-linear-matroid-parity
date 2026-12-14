import PortRouseMarked
namespace PortRouse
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {st : FiveStore.Store F} {b : Desk F P} {labels : Nat→Option Nat}
  {num past : Nat→Nat} {storage : Nat→Nat→List Nat}
open PortChart.Exit (Station Mirror Library)
open PortOwnerView (AwakeView reshape)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortScrub (atStep atRun)

open PortSwing (plusRun)

def query := block [.mov 22 12] ;;ₚ hop 22 107 2 ;;ₚ
  block [.get 22 22,.inc 22,.inc 22,.inc 22,.get 22 22]

theorem queryRun (sc : Scalars P) (u : Input F P) (d : Directory T N x b.s)
    (lo : 49≤T) (gate : x.index 107=j) (mj : j<N) (root : x.index 12=T) :
    ∃y,Runs sc u query x y (5*N+8) ∧ Untouched x y 10 23 ∧ y.index 12=T ∧
      y.index 22=b.s.g.block j := by
  let v:=setI x 22 T
  have c : Runs sc u (block [.mov 22 12]) x v 1 := by
    have e:=straight sc u x [.mov 22 12]
    simp only [after,act,root] at e
    exact e
  obtain ⟨z,r,f,a⟩:=plusRun sc u v 22 107 2 (by decide) (by decide) (by decide)
  have g : v.index 107=j := (set_ne _ _ (by decide)).trans gate
  rw [g] at r
  have ptr : z.index 22=slot T j := by
    rw [a,g,show v.index 22=T from set_eq _ _ _];unfold slot;omega
  have same (i) (u₀ : i≠11) (u₁ : i≠22) : z.index i=x.index i :=
    (f.same _ u₀ u₁).trans (set_ne _ _ u₁)
  have own : z.index (z.index 22)=owner T N (b.s.g.block j) := by
    rw [ptr,same _ (by unfold slot;omega) (by unfold slot;omega),d.slots.addr _ mj]
  let O:=owner T N (b.s.g.block j)
  have high : 49≤O:=by unfold O owner;omega
  let y:=after sc z [.get 22 22,.inc 22,.inc 22,.inc 22,.get 22 22]
  have q : Runs sc u (block [.get 22 22,.inc 22,.inc 22,.inc 22,.get 22 22]) z y 5 :=
    straight sc u z _
  have eq (l) (ul : l≠11) (um : l≠22) : y.index l=x.index l := by
    simp only [y,after,act];repeat rw [set_ne _ _ um]
    exact same _ ul um
  refine ⟨y,(c.seq (r.seq q)).mono (by omega),
    ⟨fun _ m=>eq _ (by omega) (by omega),f.field,f.val,f.res⟩,
    (eq _ (by decide) (by decide)).trans root,?_⟩
  simp only [y,after,act,set_eq,own]
  change (setI (setI (setI (setI z 22 O) 22 (O+1)) 22 (O+2)) 22 (O+3)).index (O+3)=_
  repeat rw [set_ne _ _ (by omega)]
  exact (same _ (by omega) (by omega)).trans (d.links.name _ (d.slots.bounded _ mj))

def readTag := (query ;;ₚ atStep 23 12 8) ;;ₚ hop 23 22 1 ;;ₚ block [.get 22 23]

theorem readTagRun (sc : Scalars P) (u : Input F P) (d : Directory T N x b.s)
    (lo : 49≤T) (gate : x.index 107=j) (mj : j<N) (root : x.index 12=T)
    (tag : Tagged T N x labels) (dim : x.index 1=N) :
    ∃y,Runs sc u readTag x y (20*N+14) ∧ Untouched x y 10 23 ∧ y.index 12=T ∧
      y.index 22=encode (labels (b.s.g.block j)) := by
  obtain ⟨v,r,f,base,o⟩:=queryRun sc u d lo gate mj root
  obtain ⟨z,l,g⟩:=atRun sc u v 23 12 8 (by decide) (by decide)
  obtain ⟨e,p,h,m⟩:=plusRun sc u z 23 22 1 (by decide) (by decide) (by decide)
  have size:=(f.same 1 (by decide)).trans dim
  rw [size] at l
  rw [g.fix _ (by decide) (by decide),o] at p
  have atE : e.index 23=PortArm.Donor.bank T N+b.s.g.block j:=by
    rw [m,g.sum,base,size,g.fix _ (by decide) (by decide),o];unfold PortArm.Donor.bank;omega
  have hold (i) (a : i≠11) (c : i≠23) :=
    (h.same i a c).trans (g.fix i c a)
  have same (i) (a : i<10∨23<i) : e.index i=x.index i :=
    (hold _ (by omega) (by omega)).trans (f.same i a)
  have ni:=d.slots.bounded _ mj
  let y:=setI e 22 (e.index (e.index 23))
  have w : Runs sc u (block [.get 22 23]) e y 1:=straight sc u e _
  refine ⟨y,((r.seq l).seq (p.seq w)).mono (by omega),
    ⟨fun i a=>(set_ne _ _ (by omega)).trans (same i a),h.field.trans (g.field.trans f.field),
    h.val.trans (g.val.trans f.val),h.res.trans (g.res.trans f.res)⟩,
    (set_ne _ _ (by decide)).trans ((hold _ (by decide) (by decide)).trans base),?_⟩
  change (setI _ _ _).index _=_
  rw [set_eq,atE,same _ (by unfold PortArm.Donor.bank;omega),tag _ ni]

#print axioms queryRun
#print axioms readTagRun

end PortRouse
