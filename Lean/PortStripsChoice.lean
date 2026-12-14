import PortStripsTag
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

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}


def select (t : Table) := screen t ;;ₚ
  (fork (.le 92 1) (PortShadow.world t ;;ₚ screen t) skip ;;ₚ color t)

theorem State.next (D : Job F P) (h : State t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (wide : 128≤header t) (limit : f.desk.shelf.axes.length≤4*(8*D.u.n)) :
    ∃ y i j δ,
      Runs D.sc D.u (select t) x y (fee t D.u.n (FiveScan.reads h.page.shot.task)) ∧
      0≤δ ∧ h.page.timed D.sc=some δ ∧
      (δ=0 ↔ post f.desk≠none) ∧
      Tagged t D.u R d S v s y r (q.tick δ) xs archive D.sc A rs E (f.shift δ) (w.tick f.desk f.mark δ) z₀ i j := by
  obtain ⟨v₀,m,k,g⟩ := h.screen wide
  cases e : post f.desk with
  | some win =>
    obtain ⟨i,j⟩ := win
    obtain ⟨y,u,z⟩ := k.color wide g e
    have a := Runs.no (g.testHit e).1 (Runs.skip D.sc D.u v₀) (PortShadow.world t ;;ₚ PortStrips.screen t)
    have nz : post f.desk≠none := by rw [e];simp
    refine ⟨y,i,j,0,(m.seq (a.seq u)).mono (quick t D.positive _),
      Std.le_refl _,h.instant nz,⟨fun _=>by simp,fun _=>rfl⟩,?_⟩
    rw [PortPriorityWitness.tickZero,PortPriorityWitness.shiftZero,zeroBook]
    exact z
  | none =>
    have closed := quiet h.circuit.phase.base.armed.ready.live e
    obtain ⟨l,b,j₀,_,_,_,_,c,p,pos,time,notClosed,prev,signed⟩ :=
      PortShadow.worldRun D k.circuit k.shape.panel wide limit closed k.signed
    let δ := period D.sc D.u.n f.desk l
    have after : State t D.u R d S v s b r (q.tick δ) xs archive D.sc A rs E (f.shift δ) (w.tick f.desk f.mark δ) z₀ := by
      have bd := k.shape.board.copy prev
      exact ⟨c,⟨p,⟨bd.pos,bd.B,bd.D,bd.N,bd.E,bd.rows,bd.cols⟩,k.shape.dir⟩,signed⟩
    obtain ⟨z,n,b',f'⟩ := after.screen wide
    have found : post (f.shift δ).desk≠none :=
      fun silent=>notClosed (quiet c.phase.base.armed.ready.live silent)
    obtain ⟨⟨i,j⟩,eq⟩ := Option.ne_none_iff_exists'.mp found
    obtain ⟨y,u,z'⟩ := b'.color wide f' eq
    have a := Runs.yes (g.testMiss e) (j₀.seq n) skip
    obtain ⟨price,date⟩ := h.deferred e
    refine ⟨y,i,j,δ,(m.seq (a.seq u)).mono (by rw [price];exact long t D.positive _),
      Std.le_of_lt pos,date.trans time,?_,z'⟩
    exact ⟨fun e₀=>False.elim (Std.not_le_of_gt pos (by change δ≤0;rw [e₀];exact Std.le_refl _)),
      fun neq=>False.elim (neq rfl)⟩

#print axioms State.next
end PortStrips
