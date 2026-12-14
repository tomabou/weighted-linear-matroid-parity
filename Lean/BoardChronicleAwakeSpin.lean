import BoardChronicleAwakeSpinFrame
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

def swingOrScrub := equal 25 26 (PortSwing.cmd ;;ₚ redraw) (block [])

structure Addressed (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) (rr:Roster)
    (a d:Desk F P) (ms ds:Nat→Option Nat) (e:Cue) : Prop where
  frame:SpinFrame x y u.n R
  view:AwakeView a d ms ds
  plan:Plan t u R y rr d
  tags:Tagged (PortScanArena.mark u.n R) (physical u.n) y ds
  code:Prepared y e

theorem spinNow (h:Station sc u s w)
    (view:AwakeView s.desk p₀ s.mark ms) (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (high:128≤header t) (hooks:Hooks x u.n R w routes) (reg:hold)
    (old:Mirror s w routes) (lib:Library u s w routes storage)
    (key:x.index 12=T₀) (branch:Branch x o)
    (ok:s.desk.Admissible sc c o) (route:s.desk.route s.mark c=o) (un:o≠.fuse)
    (prep:Prepared x (cue s.desk o)) (legal:(cue s.desk o).Legal N₀) (a b:Nat) :
    let out:=o.apply s.desk c a b
    let rep:=reshape out (o.apply p₀ c a b)
    ∃y,Runs sc u swingOrScrub x y (141*N₀+38) ∧
      Addressed t u R x y rr out rep (o.next s.desk c b s.mark) ms (cue s.desk o) := by
  have lo:128≤R:=by have :=PortScanArena.below t u;have :=p.arena.above;omega
  have low:26<T₀:=by unfold PortScanArena.mark;omega
  have live:=h.armed.ready.live
  have rows:=congrArg ForestLine.Executable.Shelf.rows view.shelf.symm
  have cols:=congrArg ForestLine.Executable.Shelf.cols view.shelf.symm
  have axes:=congrArg ForestLine.Executable.Shelf.axes view.shelf
  cases ok with
  | fuse=>exact False.elim (un rfl)
  | @scrub i r turn spare =>
    have skip:Runs sc u (block []) x x 0:=straight sc u x []
    refine ⟨x,(Runs.ne branch skip _).mono (by omega),.refl _ _ _,view.scrub _ _,?_,tags,prep⟩
    exact SpinFrame.plan (.refl _ _ _) p high (m:=reshape (s.desk.scrub i r) (p₀.scrub i r))
      rows
      cols
      view.height.symm (reshape.directory (d:=p₀) p.dir _)
      (reshape.words (a:=s.desk.scrub i r) p.words axes
        (fun _ _=>congrFun view.roles _))
  | @swing i r turn _ _ =>
    have mi:=live.live turn.sends
    obtain ⟨k,mk,id,agree⟩:=old.agrees h lib (Desk.swingRead route) turn.sends
    have feed:∀ j∈p₀.shelf.axes,p₀.s.g.block j=p₀.s.g.block i→j≠i→
        w.sets k j=true ∧ (p₀.s.candidate j=true ↔ j∈routes k):=by
      rw [view.shelf,view.candidate]
      intro j mj same ne
      exact agree j mj ((view.same mj mi).mp same) ne
    obtain ⟨y,l,f,words⟩:=PortSwing.run sc p high hooks reg key prep.labels.1 legal.1 mk id feed r
    have ready:=framePrep f lo prep
    have guard:y.index 12=T₀:=(f.same 12 (by decide) (by decide)
      (.inl (by unfold PortRole.bank;omega))).trans key
    have dim:y.index 1=N₀:=(f.same 1 (by decide) (by decide)
      (.inl (by unfold PortRole.bank;omega))).trans p.size
    have slot:y.index 24=p₀.s.entry i:=(Eq.trans ready.labels.3 (view.entry mi turn.sends).symm)
    obtain ⟨z,l',g,d⟩:=redrawRun (i:=i) sc u low (frameDir f lo p.dir) guard dim
      ready.labels.1 slot legal.1 ((view.entry mi turn.sends).symm ▸ legal.2.2)
    have pr:=SpinFrame.pair f g
    have ws:Words u.n R z (p₀.swing i r):=words.copy (redSame g lo) p.bound
    refine ⟨_,(Runs.eq branch (l.seq l') _).mono (by omega),pr,view.swing mi turn.sends r,?_,
        pr.tagged lo tags,g.prepared low ready⟩
    exact pr.plan p high (m:=reshape (s.desk.swing i r) (p₀.swing i r))
      rows
      cols
      view.height.symm (reshape.directory (d:=p₀.swing i r) d _)
      (reshape.words ws axes (view.spin mi r))

#print axioms spinNow
end PortUnary.Signed
