import BoardChronicleAwakePanel
namespace PortUnary.Signed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (AwakeView reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)

structure SpinFrame (x y:Ctrl F P) (n R:Nat) : Prop where
  fixed:∀i,i<10 ∨ 35<i →
      i<owner (PortScanArena.mark n R) (physical n) 0 ∨ limit (PortScanArena.mark n R) (physical n)≤i →
      i<PortRole.bank n R ∨ PortRole.bank n R+physical n≤i→y.index i=x.index i
  field:y.field=x.field
  val:y.value=x.value
  res:y.result=x.result

namespace SpinFrame
theorem refl (x:Ctrl F P) (n R:Nat) : SpinFrame x x n R :=
  ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩

theorem pair (a:PortSwing.Frame x y n R) (b:Redrawn y z (PortScanArena.mark n R) (physical n)) :
    SpinFrame x z n R :=
  ⟨fun _ m q l=>(b.keep _ (by omega) q).trans (a.same _ (by omega) (by omega) l),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem tail (a:Untouched x y 10 27) (b:SpinFrame y z n R) : SpinFrame x z n R :=
  ⟨fun _ m q l=>(b.fixed _ m q l).trans (a.same _ (by omega)),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem safe (f:SpinFrame x y u.n R) (high:128≤header t) : Protected t u R x y := by
  have :=PortScanArena.band u.n R
  refine ⟨?_,fun i _=>congrFun f.field i,fun i _ _=>congrFun f.val i,f.res⟩
  intro i l _ e
  exact f.fixed i (by omega) (by unfold owner limit PortScanArena.mark;omega)
    (by unfold PortRole.bank;omega)

theorem tagged (f:SpinFrame x y u.n R) (lo:128≤R) (tag:Tagged T₀ N₀ x ms) :
    Tagged T₀ N₀ y ms := by
  intro i hi
  exact (f.fixed _ (by unfold bank PortScanArena.mark;omega)
    (.inr (by unfold limit bank;omega)) (.inl (by unfold PortRole.bank bank PortScanArena.mark;omega))).trans
    (tag _ hi)

theorem plan (f:SpinFrame x y u.n R) (p:Plan t u R x rr p₀) (high:128≤header t)
    (rows:m.shelf.rows=p₀.shelf.rows) (cols:m.shelf.cols=p₀.shelf.cols)
    (fees:m.s.g.h=p₀.s.g.h)
    (dir:Directory T₀ N₀ y m.s) (words:Words u.n R y m) :
    Plan t u R y rr m := by
  have := PortScanArena.below t u
  have := p.arena.above
  have pr:=f.safe high
  have mask:=pr.mask p.arena
  have axes:m.shelf.axes=p₀.shelf.axes:=by rw [ForestLine.Executable.Shelf.axes,
    ForestLine.Executable.Shelf.axes,rows,cols]
  refine ⟨pr.arena p.arena,mask.space p.space ((pr.strong p.arena.above).2.1.trans p.space.dim),
    (f.fixed 1 (by decide) (.inl (by unfold owner PortScanArena.mark;omega))
      (.inl (by unfold PortRole.bank;omega))).trans p.size,dir,
    mask.encoded p.encoded,by rw [rows,cols];exact p.sides,by rw [axes];exact p.clear,
    by rw [axes];exact p.bound,words,?_⟩
  intro i mi
  unfold PortDeadlineMerge.key
  rw [f.val,fees]
  exact p.prices i (axes ▸ mi)
end SpinFrame

theorem framePrep (f:PortSwing.Frame x y n R) (lo:128≤R) (p:Prepared x e) :
    Prepared y e := by
  have keep:∀i,17<i→i≤26→y.index i=x.index i:=
    fun i x y=>f.same _ (by omega) (by omega) (.inl (by unfold PortRole.bank;omega))
  exact ⟨⟨(keep _ (by decide) (by decide)).trans p.labels.1,
      (keep _ (by decide) (by decide)).trans p.labels.2,
      (keep _ (by decide) (by decide)).trans p.labels.3⟩,
    (keep _ (by decide) (by decide)).trans p.rev,
    (keep _ (by decide) (by decide)).trans p.one⟩

theorem frameDir (f:PortSwing.Frame x y n R) (lo:128≤R)
    (d:Directory (PortScanArena.mark n R) (physical n) x book) :
    Directory (PortScanArena.mark n R) (physical n) y book := by
  apply d.copy
  intro i m q
  unfold limit PortScanArena.mark at q
  unfold PortScanArena.mark at m
  exact f.same i (by omega) (by omega) (.inl (by unfold PortRole.bank;omega))

theorem redSame (f:Redrawn x y (PortScanArena.mark n R) (physical n)) (lo:128≤R) :
    PortRole.Same n R x y := by
  intro i m _
  unfold PortRole.bank at m
  exact f.keep _ (by omega) (.inr (by unfold limit PortScanArena.mark;omega))

#print axioms SpinFrame.safe
#print axioms SpinFrame.plan
#print axioms framePrep
#print axioms frameDir
#print axioms redSame
end PortUnary.Signed
