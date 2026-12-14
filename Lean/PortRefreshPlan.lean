import PortRefreshStream
import PortScrubLaunch
import PortRoleClass
import PortFenceActual

/-! Every active endpoint may occupy any of N physical labels. No
small raw label or early-phase roster assumption is imposed. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}

abbrev rows (n : Nat) (a : Desk F P) := PortBitmap.order (physical n) a.shelf.rows
abbrev cols (n : Nat) (a : Desk F P) := PortBitmap.order (physical n) a.shelf.cols
abbrev task (n : Nat) (a : Desk F P) (cap : Option (Lex P)) :=
  a.ordered cap (rows n a) (cols n a)

def Prices (t : Table) (u : Input F P) (x : Ctrl F P) (a : Desk F P) :=
  ∀ i∈a.shelf.axes, PortDeadlineMerge.key x (ptr (queueBase t u) i)=a.s.g.h i

structure Plan (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) (r : Roster)
    (a : Desk F P) : Prop where
  arena : Arena t u R x
  space : PortFreshBank.Space t u x
  size : x.index 1=physical u.n
  dir : PortArm.Directory (mark u.n R) (physical u.n) x a.s
  encoded : Encoded t u r x
  sides : PortRoster.Shows (physical u.n) r false a.shelf.rows a.shelf.cols
  clear : a.shelf.axes.Nodup
  bound : ∀ i∈a.shelf.axes, i<physical u.n
  words : Words u.n R x a
  prices : Prices t u x a

theorem initial (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (old : Words u.n R x f.desk) (prices : Prices t u x f.desk) : Plan t u R x r f.desk := by
  refine ⟨h.arena,h.prepared.loaded.space,h.prepared.resident.buffer.live.factors.dim,
    ?_,h.prepared.resident.data,?_,h.phase.base.armed.ready.live.sparse.1,
    PortScrub.bounded h,old,prices⟩
  · rw [←h.session.desk];exact h.owners
  rw [←h.session.desk];exact h.prepared.resident.all

theorem Plan.perm (h : Plan t u R x r a) :
    (rows u.n a).Perm a.shelf.rows ∧ (cols u.n a).Perm a.shelf.cols :=
  PortBitmap.pair h.clear h.bound

theorem Plan.same (h : Plan t u R x r a) :
    (rows u.n a++cols u.n a).Perm a.shelf.axes := h.perm.1.append h.perm.2

theorem Plan.pin (h : Plan t u R x r a) (cap : Option (Lex P)) (plus row : Bool) :
    PortClass.group (physical u.n) r (bits u.n R x) plus row=labels (task u.n a cap) plus row := by
  have d := h.sides.reorder h.perm.1.symm h.perm.2.symm
  have eq : PortClass.group (physical u.n) r (bits u.n R x) plus row =
      PortClass.group (physical u.n) r (PortClass.encode (task u.n a cap)) plus row := by
    unfold PortClass.group
    apply List.filter_congr
    intro i m
    by_cases present : PortClass.side row (r i)=true
    · have mem : i∈rows u.n a++cols u.n a := by
        apply List.mem_append.mpr
        cases row with
        | true => exact .inl ((d.rows i (List.mem_range.mp m)).mp present)
        | false => exact .inr ((d.cols i (List.mem_range.mp m)).mp present)
      have read : bits u.n R x i=PortClass.encode (task u.n a cap) i := by
        unfold bits
        rw [h.words _ (h.same.subset mem)]
        change code (a.s.g.role i)=(if a.s.g.role i=.plus then 1 else if a.s.g.role i=.idle then 2 else 0)
        cases a.s.g.role i <;> rfl
      simp only [PortClass.accept,read]
    simp [PortClass.accept,present]
  rw [eq]
  exact PortClass.exactLabels rfl (fun _=>rfl) (h.same.nodup_iff.mpr h.clear)
    (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _)
    (fun i hi=>h.bound i (h.same.subset hi)) d (fun _ _=>rfl) plus row

theorem Plan.geo (h : Plan t u R x r a) (wide : 128≤header t) :
    128≤queueBase t u ∧ queueBase t u+2*physical u.n≤extent t u ∧
    extent t u+physical u.n≤R ∧ 128≤R := by
  have := PortRole.space h.arena wide
  have := PortScanArena.order t u
  have := PortScanArena.below t u
  omega

theorem Plan.room (h : Plan t u R x r a) (wide : 128≤header t) :
    Range (physical u.n) (mark u.n R) (extent t u) (queueBase t u) (copyBase (physical u.n) R) := by
  have := h.geo wide
  constructor <;> first | omega | unfold mark; omega | unfold mark copyBase;omega

abbrev head (n R : Nat) (r s : Bool) := PortRecordBank.start (heap (physical n) R) (8*n) r s
abbrev tail (n R : Nat) (r s : Bool) := PortRecordBank.top (head n R r s) (8*n)

structure Filled (t : Table) (u : Input F P) (R : Nat) (y : Ctrl F P) (a : Desk F P)
    (cap : Option (Lex P)) (trees : Trees) : Prop extends
    Banks y (8*u.n) (heap (physical u.n) R) (queueBase t u) (task u.n a cap) trees where
  first : y.index 27=queue (physical u.n) R
  last : y.index 30≤queue (physical u.n) R+4*physical u.n
  dim : y.index 1=physical u.n
  safe : ∀ i j,PortIndexFootprint.Safe (fence (physical u.n) R)
    (tail u.n R i j-4) (PortRecordBank.tag (queueBase t u) (task u.n a cap))
    y.index (trees i j) (y.index (tail u.n R i j-1))

theorem Filled.finish (h : Filled t u R y a cap trees) :
    y.index 97=R+512*physical u.n := by
  rw [h.high];unfold heap physical;omega

#print axioms initial
#print axioms Plan.perm
#print axioms Plan.same
#print axioms Plan.pin
#print axioms Plan.geo
#print axioms Plan.room
#print axioms Filled.finish

end PortRefresh
