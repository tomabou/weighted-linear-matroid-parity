import PortRouseRead
import PortRefreshRelocate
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

def headerRead (t : Table) := PortArm.address t ;;ₚ readTag

theorem headerRun (sc : Scalars P) (plan : Plan t u R x rr b)
    (low : 128≤header t) (tag : Tagged (mark u.n R) (physical u.n) x labels)
    (gate : x.index 107=j) (small : j<physical u.n) :
    ∃y,Runs sc u (headerRead t) x y (444*physical u.n+80) ∧ Untouched x y 10 27 ∧
      y.index 12=mark u.n R ∧ y.index 22=encode (labels (b.s.g.block j)) := by
  obtain ⟨z,m,f,a⟩:=PortArm.addressRun sc plan.space plan.arena plan.size
  have l:= (PortRole.space plan.arena low).2.2
  have dir:=plan.dir.copy (y:=z) (fun i lo _=>f.keep _ (by unfold mark at lo;omega))
  have tg : Tagged (mark u.n R) (physical u.n) z labels :=
    fun i h=>(f.keep _ (by unfold PortArm.Donor.bank mark;omega)).trans (tag i h)
  obtain ⟨y,r,s,b₀,n⟩:=readTagRun sc u dir (by unfold mark;omega)
    ((f.keep _ (by decide)).trans gate) small a.ptr tg a.dim
  refine ⟨y,(m.seq r).mono (by omega),⟨fun i k=>(s.same _ (by omega)).trans (f.keep _ (by omega)),
    s.field.trans f.field,s.val.trans f.val,s.res.trans f.res⟩,b₀,n⟩

theorem update (f : Untouched x y 10 27) (wide : 128≤header t)
    (p : Plan t u R x rr b) : Plan t u R y rr b := by
  refine p.relocated (fun _ h=>f.same _ (by omega)) ?_
  intro i hi
  rw [←p.prices _ hi,PortDeadlineMerge.key,f.val];rfl

theorem hooksChange (f : Untouched x y 10 27) (low : 128≤R)
    (pos : 0<n) (hooks : Hooks x n R w routes) : Hooks y n R w routes := by
  have gap:=(PortGauge.Trim.Yard.Files.space pos (Nat.zero_le _) R).upper
  intro k m
  have a:=hooks k m
  dsimp only
  rw [f.same _ (by unfold handle;omega)]
  refine ⟨a.1,a.2.1,?_⟩
  intro i hi mi
  have :=a.1
  unfold depot at this
  exact (f.same _ (by omega)).trans (a.2.2 _ hi mi)

def trigger (t : Table) := (headerRead t ;;ₚ block [.lit 10 0]) ;;ₚ
  equal 22 10 (PortRole.activate t) (block [.dec 22] ;;ₚ shift)

theorem triggerRun (h : Station sc u f w) (p : Library u f w routes storage)
    (q : Mirror f w routes) (disc : f.desk.discover=some (i,j))
    (view : AwakeView f.desk b f.mark labels)
    (plan : Plan t u R x rr b) (wide : 128≤header t)
    (tag : Tagged (mark u.n R) (physical u.n) x labels)
    (hooks : Hooks x u.n R w routes) (reg : x.index (R+298*physical u.n)=vault u.n R)
    (gate : x.index 107=j) :
    ∃y,Runs sc u (trigger t) x y (900*physical u.n+165) ∧
      PortRole.Safe u.n R x y ∧ Words u.n R y (f.rising i j).desk := by
  have old:=h.armed.ready.live
  obtain ⟨_,send,idle,_,edge⟩:=old.discovered disc
  have live := (Shelf.places old.sparse edge).2
  have small : j<physical u.n:=plan.bound _ (by rwa [view.shelf])
  have l:= (PortRole.space plan.arena wide).2.2
  have pos : 0<u.n:=by unfold physical at small;omega
  obtain ⟨z,e,s,a,o⟩:=headerRun sc plan wide tag gate small
  have live1 : labels (b.s.g.block j)=f.mark (f.desk.s.g.block j):=view.tags _ live
  rw [live1] at o
  let v:=setI z 10 0
  have first : Runs sc u (block [.lit 10 0]) z v 1 := straight sc u _ _
  have init : Untouched x v 10 27 :=
    ⟨fun k m=>(set_ne _ _ (by omega)).trans (s.same _ m),s.field,s.val,s.res⟩
  have top : v.index 10=0:=set_eq _ _ _
  have eq : v.index 22=encode (f.mark (f.desk.s.g.block j)) := (set_ne _ _ (by decide)).trans o
  cases key : f.mark (f.desk.s.g.block j) with
  | none =>
    have pv:=update init wide plan
    have words : Words u.n R v f.desk := by
      intro i hi
      rw [←view.roles]
      exact pv.words _ (by rwa [view.shelf])
    obtain ⟨y,r,held,out⟩:=PortRole.awake h.armed.ready key disc wide pv.space pv.arena pv.size
      ((init.same _ (by decide)).trans gate) (fun m mm=>pv.bound _ (by rwa [view.shelf])) words
    have yes:v.index 22=v.index 10:=by rw [eq,key,top];rfl
    refine ⟨y,((e.seq first).seq (Runs.eq yes r _)).mono (by omega),
      ⟨fun i h t=>(held.keep _ h t).trans (init.same i (by omega)),
        held.val.trans init.val,held.field.trans init.field,held.res.trans init.res⟩,out⟩
  | some d =>
    have no:v.index 22≠v.index 10:=by rw [eq,key,top,encode];omega
    let z' := setI v 22 (v.index 22-1)
    have drop : Runs sc u (block [.dec 22]) v z' 1:=straight sc u _ _
    have m : Untouched x z' 10 27 :=
      ⟨fun k h=>(set_ne _ _ (by omega)).trans (init.same _ h),init.field,init.val,init.res⟩
    have label : z'.index 22=d := by
      change (setI v 22 _).index _=_
      rw [set_eq,eq,key,encode];omega
    have root : z'.index 12=mark u.n R:=by
      exact (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans a)
    obtain ⟨y,r,held,out⟩:=shiftRun sc (update m wide plan) wide
      (hooksChange m l pos hooks) ((m.same _ (by omega)).trans reg) root label
      view h p q live idle ((m.same _ (by decide)).trans gate) key i
    refine ⟨y,((e.seq first).seq (Runs.ne no (drop.seq r) _)).mono (by omega),
      ⟨fun i h t=>(held.keep _ h t).trans (m.same i (by omega)),
        held.val.trans m.val,held.field.trans m.field,held.res.trans m.res⟩,out⟩

#print axioms headerRun
#print axioms update
#print axioms hooksChange
#print axioms triggerRun

end PortRouse
