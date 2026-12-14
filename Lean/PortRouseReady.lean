import PortRousePatch
import PortDeepAwake
import PortEpochAwake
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

open PortRole (Duplex)

theorem awakeFile (m : Duplex u.n R x y)
    (p : Ready t u R x st rr w b labels num past) (wide : 128≤header t)
    (view : AwakeView f.desk b f.mark labels)
    (words : Words u.n R y (f.rising i j).desk)
    (dir : Directory (mark u.n R) (physical u.n) y (result f b i j).s) :
    Ready t u R y st rr w (result f b i j) labels num past := by
  have a:=PortFreshBank.before t u
  have l:=p.plan.arena.above
  have o:=PortScanArena.order t u
  have w₀:=PortScanArena.below t u
  have gap:=p.bank.space.upper
  have low:=(PortRole.space p.plan.arena wide).2.2
  have hi := p.plan.arena.safe
  have band:=PortScanArena.band u.n R
  have g (i) (lo : i<10∨header t≤i) (hi : i<R) :=
    m.keep i (by omega) (by unfold mark;omega) (by unfold bank;omega)
  have h := g (header t+1) (by omega) (by omega)
  have s:=p.plan.space
  have ar:=p.plan.arena
  have moved : Arena t u R y ∧ Space t u y :=
    ⟨⟨ar.above,by rw [h];exact ar.safe,(g _ (by omega) (by omega)).trans ar.first,
      (g _ (by omega) (by omega)).trans ar.last⟩,
      ⟨(g _ (by omega) (by omega)).trans s.dim,(g _ (by omega) (by omega)).trans s.pairs,
        s.small,by rw [h];exact s.room⟩,
      (g _ (by omega) (by omega)).trans s.rank,by rw [h];exact s.high,s.even,s.legal⟩
  have plan : Plan t u R y rr (result f b i j) := by
    have sf : (result f b i j).shelf=b.shelf := view.shelf.symm
    refine ⟨moved.1,moved.2,(g _ (by omega) (by omega)).trans p.plan.size,dir,?_,
      by rw [sf];exact p.plan.sides,by rw [sf];exact p.plan.clear,
      by rw [sf];exact p.plan.bound,words,?_⟩
    · intro l hi
      change l<physical u.n at hi
      exact (g _ (by omega) (by omega)).trans (p.plan.encoded _ hi)
    intro l ml
    change _=f.desk.s.g.h l
    rw [PortDeadlineMerge.key,m.val,←view.height]
    exact p.plan.prices _ (by rwa [←sf])
  have live : PortClip.Live t u st y := by
    refine StencilPivotWindow.keep p.live ?_ (fun i _=>congrFun m.field i)
    intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortGauge.Deck.key t u.n ∨ x.index (header t+1)≤i at e
    have bound:=PortGauge.Deck.span t u.n
    have pos:=p.bank.space.nonzero
    exact m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega)
  have tags : Tagged (mark u.n R) (physical u.n) y labels :=
    fun i hi => (m.keep _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank;omega) (by unfold PortArm.Donor.bank mark bank;omega)).trans (p.tags i hi)
  apply p.parked _ plan live tags
  intro i e
  unfold PortStrips.InPark at e
  exact ⟨m.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega),congrFun m.val i⟩

theorem run (h : Station sc u f w) (pages : Library u f w routes storage)
    (q : Mirror f w routes) (disc : f.desk.discover=some (i,j))
    (view : AwakeView f.desk b f.mark labels)
    (p : Ready t u R x st rr w b labels num past) (wide : 128≤header t)
    (hooks : Hooks x u.n R w routes) (win : PortClockShift.pair x=(i,j)) :
    ∃y,Runs sc u (cmd t) x y (1334*physical u.n+246) ∧ Duplex u.n R x y ∧
      Ready t u R y st rr w (result f b i j) labels num past ∧
      AwakeView (f.rising i j).desk (result f b i j) (f.rising i j).mark labels := by
  have v:=h.armed.ready.live
  have live:=(Shelf.places v.sparse (v.discovered disc).2.2.2.2).2
  obtain ⟨y,r,m,z,d⟩:=patchRun h pages q disc view p.plan wide p.tags hooks p.reg.base win
  exact ⟨y,r,m,awakeFile m p wide view z d,adapt view live⟩

#print axioms awakeFile
#print axioms run

end PortRouse
