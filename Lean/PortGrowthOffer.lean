import PortGrowthFrame
import PortShadowOffer
/-! Normal births arise from the indicated physical encounter, not a branch or frame oracle. -/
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
open BoardCalendar (Log History)
open PortPivot (Bid)
open FiveStore (Store)
open PortClip (Encounter Offered site)
open PortFreshBank (Stored)
open PortGauge.Trim.Yard.Files (rootCell)
open PortScanArena (limit Protected)
open PortChart.Exit.Reopen.Gauge.Stack (birth extend retained)
open PortChart.Exit.Reopen.Gauge (bornData)
open PortRefresh (Prices Plan)
open PortShadow (Signed Static)
variable {F P L : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R b p : Nat} {xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {q : Log F P} {sc : Scalars P}
  {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : PortPulse.Archive}
  {a : Desk F P} {c : Cutout} {routes : Nat→List Nat}

theorem Trail.static (m : Trail x y n R k) (pair : 2*k+1<physical n) (low : 128≤R) :
    Static n R x y := by
  have d:=(place R pair).lower
  exact fun i l h=>m.bank pair i (by unfold fixed;omega) (by omega)

theorem Trail.offer (m : Trail x y u.n R k) (wide : 128≤header t)
    (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j) :
    Offered t u R d S v s y r q k ys archive sc A rs E f w i j := by
  have g:=h.collision
  have pair:=g.start.loaded.stock.room k List.mem_cons_self
  have e:=m.protected pair rfl wide
  have l:=(PortRole.space h.arena wide).2.2
  have lo:=(place R pair).lower
  have same (i) (p : R≤i) (q : i<R+280*physical u.n) :=
    m.bank pair i (by unfold fixed;omega) (by omega)
  have fork (i) (p : 24≤i) (q : i≤28) := m.bank pair i (by unfold fixed;omega) (by omega)
  refine ⟨⟨e.prepared h.arena g.start,e.session h.arena g.session,g.meet,g.root,g.dir,g.valid,
     g.actual,g.same,(fork _ (by decide) (by decide)).trans g.pointer,g.zero⟩,
    ⟨h.arms.directory.copy ?_,?_,h.arms.root,(fork _ (by decide) (by decide)).trans h.arms.leader,
      (fork _ (by decide) (by decide)).trans h.arms.previous⟩,h.net,e.arena h.arena,?_,
    h.own,h.renew,h.room,(fork _ (by decide) (by decide)).trans h.gate⟩
  · intro i lo up
    exact same i (by unfold mark at lo;omega) (by unfold PortArm.limit mark at up;omega)
  · intro i hi
    exact (same _ (by unfold owner mark;omega) (by unfold owner mark;omega)).trans
      (h.arms.painted i hi)
  intro i hi
  exact (same _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank mark;omega)).trans (h.tags i hi)

theorem offered (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j)
    (phase : OpenPhase sc u f w) (parent : ∃ p,(site q f i j k).stem=some p)
    (wide : 128≤header t) (roles : Words u.n R x (f.fuseAt i j (2*k) (2*k+1)).desk)
    (reg : Registry x (physical u.n) R (vault u.n R) b)
    (loc : Locator x u.n R) (lock : Locked x u.n R w routes) :
    ∃y,Runs sc u (record t) x y (559*physical u.n+115) ∧
      Trail x y u.n R k ∧ Offered t u R d S v s y r q k ys archive sc A rs E f w i j ∧
      Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Filed y u.n R k f.desk (f.desk.indexedFork i j) w routes := by
  let c := f.desk.indexedFork i j
  have g:=h.collision
  have loaded:=g.start.loaded
  have pair:=loaded.stock.room k List.mem_cons_self
  have high:=loaded.stock.high
  have free:=(loaded.stock.toReady.fresh c).1
  have sides:=g.start.resident.all
  have arm : Marked (mark u.n R) (physical u.n) x q.desk.s c:=h.arms
  obtain ⟨p,st⟩:=parent
  change q.desk.s.before c=some p at st
  rw [g.session.desk] at high free arm st sides
  have fresh : f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1)):=free
  have role : Words u.n R x (f.desk.clip c (2*k) (2*k+1)):=by
    simpa only [Frontline.fuseAt,g.dir] using! roles
  obtain ⟨y,step,trail,file⟩:=recordRun sc loaded.space loaded.stored h.arena
    g.start.resident.buffer.live.factors.dim reg pair loc wide g.start.resident.data
    sides arm role high st fresh
  have lay:=phase.base.escrow.layout
  have lo:=(place R pair).lower
  have ro : 128≤R:=(PortRole.space h.arena wide).2.2
  refine ⟨y,step,trail,trail.offer wide h,?_,pair,trail.locator pair loc,
    file.carry lock pair fresh st high lay,?_,?_⟩
  · simp only [Frontline.fuseAt,g.dir]
    exact role.copy (fun _ l b=>trail.bank pair _ (by unfold fixed;unfold bank at l;omega)
      (by unfold bank at b;omega)) (PortRole.clippedBound high pair)
  · intro i l
    rw [(bornData (w:=w) fresh st).1]
    exact file.masks _ l
  intro i l
  have cs : (w.folder f.desk c (2*k) (2*k+1)).cs=Desk.spare w.cs::w.cs:=by
    simp [Books.folder,st,Books.attach]
  rw [cs,List.mem_cons] at l
  rcases l with rfl|l
  · rw [(bornData (w:=w) fresh st).2];exact pair
  rw [(previous (k:=k) st l).2]
  exact high _ (donor lay l)
#print axioms Trail.static
#print axioms Trail.offer
#print axioms offered

end PortGrowth
