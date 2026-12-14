import PortGrowthPress
import PortShadowRepair

/-! The actual DAG traversal performs no price mutation. The resulting
book has the changed physical field store and exactly the old heights. -/
namespace PortShadow
open PortRefresh (Prices)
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
open PortScrub (build seedRun prepareRun Surround Sorted Sorted.retain bounded stateRead driverRun cmd)
open PortCue (sweptBook SpentCue)

theorem repairFiles (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (noted u archive))
    (wide : 128≤header t) (silent : f.desk.s.Calm f.desk.shelf.M)
    (old : Words u.n R x f.desk) (prices : Prices t u x f.desk) (signed : Signed u.n R x f.desk w) :
    ∃ y z,Runs sc u (cmd t) x y (1024*physical u.n+price t (FiveBound.width u.n) (deck f (order f)).length) ∧
      Plays (physical u.n) s (deck f (order f)) z ∧ Prices t u y (sweep f).desk ∧
      Signed u.n R y (sweep f).desk w ∧ Static u.n R x y ∧ PortGrowth.Steady x y u.n R ∧
      (SpentCue u f v z (noted u archive) →
        ∃ q',Circuit t u R d S (sweptBook u f v) z y r q' xs archive sc A rs E
          (sweep f) w (noted u archive) ∧ History sc q q' ∧ Clear (sweep f) ∧
          Words u.n R y (sweep f).desk) := by
  have b := (PortRole.space h.arena wide).2.2
  obtain ⟨z,start,fr,init⟩ := seedRun sc h.prepared.loaded.space h.arena
    h.prepared.resident.buffer.live.factors.dim
  have m : Surround (physical u.n) (mark u.n R) x z := Surround.ofLow fr
  have c := h.keep (m.safe wide) (fun i l _=>fr.same i (by unfold mark at l;omega))
  have a := old.copy (m.same b) (bounded h)
  obtain ⟨y,ds,r,k,sr⟩ := stateRead c wide a init
  have ready := sr.retain c wide k
  have next := a.copy (k.same b) (bounded h)
  obtain ⟨out,s',finish,written,plays,trail,clear,ok⟩ := driverRun ready silent sr
  have le := h.prepared.loaded.space.legal
  refine ⟨out,s',((start.seq r).seq finish).mono (by unfold physical;omega),plays,?_,?_,?_,?_,?_⟩
  · unfold Prices
    rw [trail.structural.1,trail.structural.2.2.2.1]
    exact prices.read (written.val.trans (k.val.trans fr.val))
  · unfold Signed SignedAt
    rw [trail.structural.2.2.2.1]
    exact signed.copy (written.val.trans (k.val.trans fr.val))
  · intro i l p
    exact (written.region ready.arena _ l (by omega)).trans
      ((k.keep i (by omega) (by unfold PortScrub.workBase mark;omega)).trans (fr.same i (by omega)))
  · have lo:=PortScanArena.below t u
    have above:=ready.arena.above
    refine ⟨?_,fun i _=>congrFun (written.val.trans (k.val.trans fr.val)) i⟩
    intro i l p
    exact (written.free ready.arena _ (by omega) p).trans
      ((k.keep i (by omega) (by unfold PortScrub.stop PortScrub.workBase mark;omega)).trans
        (fr.same i (by omega)))
  intro paid
  obtain ⟨q',result,path⟩ := written.retain ready trail plays ok paid
  exact ⟨q',result,path,clear,written.roles ready trail next⟩

#print axioms repairFiles

end PortShadow
