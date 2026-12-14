import PortRouseBack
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

def rowBit (x : Ctrl F P) (j T B S O d i : Nat) :=
  if d=j then PortSwing.nextBit x T B S O d i else nextBit x T B S O d i

theorem written (view : AwakeView f.desk b f.mark labels) (plan : Plan t u R x rr b)
    (md : d∈f.desk.shelf.axes) (blk : f.desk.s.g.block d=f.desk.s.g.block j)
    (stem : d=(f.pool j).stem) (apart : d∉(f.pool j).ports)
    (agree : ∀i∈f.desk.shelf.axes, f.desk.s.g.block i=f.desk.s.g.block j→i≠d→
      w.sets k i=true ∧ (i∈(f.pool j).ports ↔ i∈routes k))
    (row : ∀i<physical u.n,w.sets k i=true→x.index (S+i)=(decide (i∈routes k)).toNat)
    (mk : l∈f.desk.shelf.axes) :
    rowBit x j (mark u.n R) (bank u.n R) S (x.index (slot (mark u.n R) d)) d l =
      code ((f.rising i j).desk.s.g.role l) := by
  have atb : l∈b.shelf.axes:=by rwa [view.shelf]
  have sd:=plan.bound d (by rwa [view.shelf])
  have sl:=plan.bound _ atb
  have eq := view.same mk md
  rw [blk] at eq
  change _=code ((f.desk.s.wake (f.pool j) i j).g.role l)
  simp only [rowBit,PortSwing.nextBit,nextBit,plan.dir.slots.addr _ sd,plan.dir.slots.addr _ sl,
    Book.wake,ForestLine.Executable.Roster.send,←stem]
  by_cases h : l=d
  · subst l
    by_cases h : d=j
    · subst j
      simp only [ite_true]
      simp only [ite_eq_right apart];rfl
    simp only [ite_true,ite_eq_right h,ite_eq_right (Ne.symm h),ite_eq_left blk]
    rfl
  simp only [ite_eq_right h]
  by_cases on : f.desk.s.g.block l=f.desk.s.g.block j
  · obtain ⟨mask,ports⟩:=agree _ mk on h
    simp only [ite_eq_left on,eq.mpr on,ite_true,row _ sl mask]
    by_cases h₀ : d=j
    · simp only [ite_eq_left h₀,ite_eq_left h₀.symm]
      by_cases l₀ : l∈(f.pool j).ports
      · rw [ite_eq_left l₀,decide_eq_true (ports.mp l₀)];rfl
      rw [ite_eq_right l₀,decide_eq_false (fun a=>l₀ (ports.mpr a))];rfl
    simp only [ite_eq_right h₀,ite_eq_right (Ne.symm h₀),ite_eq_right h];rfl
  have no : owner (mark u.n R) (physical u.n) (b.s.g.block l)≠
      owner (mark u.n R) (physical u.n) (b.s.g.block d):=by
    have : b.s.g.block l≠b.s.g.block d:=fun z=>on (eq.mp z)
    unfold owner;omega
  simp only [ite_eq_right on,ite_eq_right no,ite_self]
  rw [plan.words _ atb,view.roles]

def fill := equal 22 107 PortSwing.stripe stripe

theorem fillRun (sc : Scalars P) (u : Input F P)
    (a : PortSwing.Beam x N T B S O d 0)
    (h : PortSwing.Room N T B S) (gate : x.index 107=j) :
    ∃y,Runs sc u fill x y (N*16+4) ∧ Keep x y 28 35 B (B+N) ∧
      ∀l<N,y.index (B+l)=rowBit x j T B S O d l := by
  by_cases e : d=j
  · obtain ⟨y,g,k⟩:=PortSwing.stripeRun sc u a h
    refine ⟨y,(Runs.eq (a.bud.trans (e.trans gate.symm)) g stripe).mono (by omega),k.toKeep,?_⟩
    intro l t
    rw [rowBit,ite_eq_left e,k.output l t]
  obtain ⟨y,g,k⟩:=stripeRun sc u a h
  have sep : x.index 22 ≠ x.index 107:=by rw [a.bud,gate];exact e
  refine ⟨y,(Runs.ne sep g PortSwing.stripe).mono (by omega),k.toKeep,?_⟩
  intro l t
  rw [rowBit,ite_eq_right e,k.output l t]

#print axioms written
#print axioms fillRun

end PortRouse
