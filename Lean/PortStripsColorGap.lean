import PortStripsColor
import PortStripsScreenGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)


theorem Scanned.colorRunGap (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (m : Scanned t u R x r f.desk) (wide : 128≤header t)
    (choice : post f.desk=some (i,j)) :
    ∃ y,Runs sc u (color t) x y (410*physical u.n+53) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Surface t u R y r f.desk ∧ Branch f.desk i j (y.index 36) ∧
      y.index 37=1 ∧ pair y=(i,j) ∧ y.index 97=R+24*physical u.n ∧ y.value=x.value ∧ Parked u.n R x y := by
  obtain ⟨left,right,kind⟩ := contact h.phase.base.armed.ready.live choice
  have geo := m.panel.geo wide
  obtain ⟨b,k,held,eq,res⟩ := h.captured wide geo.1 (m.testHit choice).2 (m.ids _ left) (m.ids _ right)
  obtain ⟨c,l,fr,arr⟩ := recoverRun sc res.prepared.loaded.space res.arena res.prepared.resident.buffer.live.factors.dim
  have p : pair c=(i,j) := by
    rw [PortClockShift.pair,fr.keep 106 (by decide),fr.keep 107 (by decide)];exact eq
  have e : c.index 107=j := congrArg Prod.snd p
  obtain ⟨y,n,g,a36,a37⟩ := PortOrder.lookRun sc u
    ((fr.keep 1 (by decide)).trans res.prepared.resident.buffer.live.factors.dim)
    arr geo.2.2.2 (by rw [e];exact m.panel.bound _ right)
  have sama (z : Nat) (hz : z<10 ∨ 128≤z) : y.index z=x.index z :=
    (g.keep z (by omega) (by omega) (by omega)).trans
      ((fr.keep z (by omega)).trans (held.keep z (by omega)))
  have val := g.val.trans (fr.val.trans held.val)
  have alive : Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ :=
    h.keep ⟨fun i hi _ _=>sama i (by omega),
      fun _ _=>congrFun (g.field.trans (fr.field.trans held.field)) _,
      fun _ _ _=>congrFun val _,g.res.trans (fr.res.trans held.res)⟩
      (fun i low _=>sama _ (by unfold mark at low;omega))
  have sense : Words u.n R y f.desk := by
    intro i l
    exact (sama _ (by unfold bank;omega)).trans (m.panel.words _ l)
  have price : Prices t u y f.desk := by
    intro i h
    rw [key,val]
    exact m.panel.prices i h
  refine ⟨y,((k.seq l).seq n).mono (by omega),alive,
    ⟨PortRefresh.initial alive sense price,
      m.board.copy (fun i lo _=>sama _ (by unfold base at lo;omega)),m.dir⟩,
    ?_,a37,g.pairEq.trans p,(g.keep 97 (by decide) (by decide) (by decide)).trans arr,val,fun i site => ⟨sama i (.inr (site.left m.board.pos).2),congrFun val i⟩⟩
  rw [a36,e,fr.keep _ (by unfold bank;omega),held.keep _ (by unfold bank;omega),
    m.panel.words j right]
  exact kind


#print axioms Scanned.colorRunGap

end PortStrips
