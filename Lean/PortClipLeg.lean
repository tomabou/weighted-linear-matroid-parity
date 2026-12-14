import PortClipState
import PortScanGuard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The common physical leg from an actual collision through the
allocator, persistent role edit, and the concrete source-branch test.
All metadata below the live chart is preserved as required. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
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

open PortScanArena (Guard)
open PortChart.Replay (Untouched)
open RollKernel (Recipe)

def leg (t : Table) := PortRosterFuse.code t ;;ₚ block [.lit 11 0]
def program {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) :=
  leg a.tab ;;ₚ fork (.le 24 11) skip (cmd a)

structure Leg (t : Table) (u : Input F P) (x y : Ctrl F P) (k : Nat) : Prop where
  clear : y.index 11=0
  tip : y.index 22=2*k
  bud : y.index 23=2*k+1
  parent : y.index 24=x.index 24
  gate : y.index 25=x.index 25
  bits : ∀ i,i<physical u.n → y.index (queueBase t u+i)=x.index (queueBase t u+i)
  high : 2*k+1<physical u.n
  guard : Guard t u x y
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem reset (h : Staged t u d S v s x r q ys z₁ sc A rs E f)
    (keep : Untouched x y 10 21) : Staged t u d S v s y r q ys z₁ sc A rs E f := by
  have g := PortRoster.Frame.scratch keep t u
  have a := h.resident
  have l := g.layout a.layout
  exact ⟨⟨⟨g.tracks a.banks.tracked,g.manifest a.banks.manifest,
    Nat.le_trans (Nat.le_add_right _ _) l.room⟩,g.buffer a.layout a.buffer,
    a.old,g.res.trans a.empty,l,a.data.scratch keep,a.all⟩,h.session.desk,
    h.session.armed,h.session.ready.roster g,h.session.meter,h.session.cover,h.session.reverse⟩

theorem enter
    (h : Prepared t u d S v s x r q (k::ys) z₀) (hs : Session t u z₀ sc A rs E q f x (k::ys))
    (m : f.desk.meet=some (i,j)) (p : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (dir : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse)
    (val : PortLedger.Valid (lines u.m u.n) z₁) (actual : demand z₁=demand z₀+1)
    (old : z₁.start=z₀.start)
    (arg : x.index 24=encode (clip q (f.desk.indexedFork i j) k).stem) :
    ∃ y, Runs sc u (leg t) x y (PortRosterFuse.fee (physical u.n)+1) ∧ Leg t u x y k ∧
      History sc q (q.fold (f.desk.indexedFork i j) (2*k) (2*k+1)) ∧
      (f.fuseAt i j (2*k) (2*k+1)).desk.stock<f.desk.stock ∧
      Staged t u d S v s y (mark r q.desk.shelf (clip q (f.desk.indexedFork i j) k))
        (q.fold (f.desk.indexedFork i j) (2*k) (2*k+1)) ys z₁ sc A rs E
        (f.fuseAt i j (2*k) (2*k+1)) := by
  obtain ⟨b,k',ys',a,⟨mid,g,e⟩,eq,l,h',small,reg,path,pr,post⟩ :=
    PortRosterFuse.stage h hs m p dir val actual old arg
  cases eq
  let y := setI b 11 0
  have mov : Runs sc u (block [.lit 11 0]) b y 1 := straight sc u b _
  have stay : Untouched b y 10 21 :=
    ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have low := PortFreshBank.before t u
  have L := PortRoster.bounds t u
  have first := Guard.fresh g
  have second := Guard.roster e.frame
  have third := Guard.roster (PortRoster.Frame.scratch stay t u)
  refine ⟨y,a.seq mov,⟨rfl,l,h',reg,?_,?_,small,(first.trans second).trans third,
    e.val.trans g.val,e.field.trans g.field,e.res.trans g.res⟩,path,pr,reset post stay⟩
  · exact (e.frame.arg (by decide) (by decide)).trans (g.low _ (by decide) (by omega))
  intro i hi
  have high : queueBase t u+i<positions t u := by unfold positions physical at *;omega
  exact (stay.same _ (by omega)).trans ((e.bank _ (by omega) high).trans
    (g.low _ (by omega) (by omega)))

#print axioms enter
end PortClip
