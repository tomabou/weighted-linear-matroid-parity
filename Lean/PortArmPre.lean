import PortArmState
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Resolve the real donor list, occupancy update, workspace and next
directory before invoking the old single-step clip command. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}


abbrev released (u : Input F P) (f : Frontline F P) (i j : Nat) :=
  roster f.mark ((f.desk.indexedFork i j).keys f.desk.s.g.block) (physical u.n)

abbrev Tags (u : Input F P) (R : Nat) (x : Ctrl F P) (f : Frontline F P) :=
  Tagged (mark u.n R) (physical u.n) x f.mark

abbrev Shipment (u : Input F P) (R : Nat) (x : Ctrl F P) (f : Frontline F P) (i j : Nat) :=
  Parcel (mark u.n R) (physical u.n) (released u f i j) x

structure BatchFrame (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  arena : Arena t u R y
  base : x.index (header t+1)≤y.index (header t+1)
  fixed : ∀ i,PortFreshBank.top t u≤i→i<x.index (header t+1)→
    i<mark u.n R ∨ mark u.n R+12*physical u.n≤i→y.index i=x.index i

omit [IntModule P] [LE P] [DecidableLE P] [LT P] [DecidableEq P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [DecidableEq F] in
theorem BatchFrame.compose (a : Arena t u R x)
    (n : 0<physical u.n) (first : Stage t u R x y) (second : Window t u R y z) :
    BatchFrame t u R x z := by
  have p := first.protected n
  have ar := p.arena a
  have base := (second.protected.strong a.above).1.trans (p.strong a.above).1
  have high := PortFreshBank.before t u
  have endQ : positions t u=queueBase t u+2*physical u.n := rfl
  refine ⟨second.protected.arena ar,Nat.le_of_eq base.symm,?_⟩
  intro i lo _ outside
  unfold PortFreshBank.top at lo
  exact (second.keep _ (by omega) (by omega) (by unfold PortArm.limit;omega)).trans
    (first.keep _ (by omega) (by unfold PortArm.Donor.bank PortArm.Donor.last;omega))

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [DecidableEq F] in
theorem BatchFrame.keep (a : BatchFrame t u R x y) (guard : Guard t u y z) :
    BatchFrame t u R x z :=
  ⟨guard.keep a.arena,Nat.le_trans a.base guard.baseOk,fun _ l r c=>
    (guard.fixed _ l (Nat.lt_of_lt_of_le r a.base)).trans (a.fixed _ l r c)⟩

def arrange (t : Table) := PortArm.Donor.stage t ;;ₚ PortArm.apply t
def arrangeFee (n : Nat) := PortArm.Donor.allowance (physical n)+PortArm.cost (physical n)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem supply (h : Collision t u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (ar : Arena t u R x) (arms : ReadyArms u R x q f i j) (tags : Tags u R x f) :
    ∃ z, Runs sc u (arrange t) x z (arrangeFee u.n) ∧ BatchFrame t u R x z ∧
      Collision t u d S v s z r q k ys z₀ z₁ sc A rs E f i j ∧
      z.index 25=x.index 25 ∧ z.value=x.value ∧ z.result=x.result ∧ mask t u (site q f i j k).inside z ∧
      Owners u R z (step q f i j k) ∧
      Tags u R z (f.fuseAt i j (2*k) (2*k+1)) ∧ Shipment u R z f i j := by
  have hn := Nat.lt_of_lt_of_le h.start.resident.buffer.live.positive h.start.resident.buffer.live.narrow
  obtain ⟨y,e,m,tag,bundle⟩ := PortArm.Donor.stageRun sc h.start.loaded.space
    h.start.loaded.stored ar h.start.resident.buffer.live.factors.dim arms tags h.pointer
  have f₀ := m.protected hn
  have ready := m.marked ar arms
  have atY : Collision t u d S v s y r q k ys z₀ z₁ sc A rs E f i j :=
    ⟨f₀.prepared ar h.start,f₀.session ar h.session,h.meet,h.root,h.dir,
      h.valid,h.actual,h.same,(m.arg ar (by decide) (by decide) (by decide)).trans h.pointer,h.zero⟩
  have ay := f₀.arena ar
  obtain ⟨z,g,b,collision,marks,dir⟩ := entry atY ay ready
  have high := (PortArm.room ar).2.2.1
  have qbase : positions t u=queueBase t u+2*physical u.n := rfl
  have lo := (PortArm.room ar).2.1
  have loc := location u.n R
  have free (j : Nat) (p : PortArm.Donor.bank (mark u.n R) (physical u.n)≤j) :
      z.index j=y.index j := by
    unfold PortArm.Donor.bank at p
    exact b.keep j (by omega) (by omega) (by unfold PortArm.limit;omega)
  rw [h.session.desk] at tag bundle
  refine ⟨z,e.seq g,BatchFrame.compose ar hn m b,collision,
    (b.arg ay _ (by decide) (by decide)).trans (m.arg ar (by decide) (by decide) (by decide)),
    b.val.trans m.val,b.res.trans m.res,marks,dir,?_,bundle.copy (fun j l _=>free _ (by unfold PortArm.Donor.bank;unfold PortArm.Donor.head at l;omega))⟩
  change Tagged _ _ z ((f.desk.route f.mark (f.desk.indexedFork i j)).next
    f.desk (f.desk.indexedFork i j) (2*k+1) f.mark)
  rw [h.dir]
  exact fun j hj=>(free _ (Nat.le_add_right _ _)).trans (tag j hj)

#print axioms BatchFrame.compose
#print axioms supply
end PortClip
