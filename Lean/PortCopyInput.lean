import PortCopyRaw
/-! Recover the raw input strip from endpoint words preserved by the
actual paired rank updates and by the physical roster pass. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels Runs Cmd queueBase extent positions)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortCopyRoster (replay Window)
open PortCopyLedger (assign book)
open PortTwin (Site Built)
open PortRawPath (Resident Cut)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortGauge.Deck (Saved)

variable {w : Ctrl F P} {c deg : Nat}

open PortGauge.Reroll (control)
open PortGauge.Deck (key)
open PortCopyContact (Ready log)
open PortRoster.Roles (Wide)
open PortRoster (bounds regions)
open PeelArray (Block)
variable {L : List Nat}


structure Strip (t : Table) (u : Input F P) (x : Ctrl F P) (L : List Nat)
    (M J : Nat) (h : Harvest F P) : Prop where
  order : L.Perm (h.board.X++h.board.Y)
  raw : Block x.index (queueBase t u) L
  past : x.index (control t u.n+13)=queueBase t u+L.length
  start : x.index (control t u.n+12)=queueBase t u
  pre : queueBase t u+L.length≤M
  post : extent t u+physical u.n≤control t u.n
  after : control t u.n+13<J

def walk (h : Harvest F P) (L : List Nat) := L++extra h.board.newGates

theorem order (a : L.Perm (h.board.X++h.board.Y)) :
    (walk h L).Perm ((h.board.X++h.board.C)++(h.board.Y++h.board.T)) := by
  have src:=(a.append (split h.board.newGates))
  refine src.trans ?_
  simp only [Proposal.C,Proposal.T,List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

theorem Ready.bound (ready : Ready t u b S v s x r h z) (a : L.Perm (h.board.X++h.board.Y)) :
    (walk h L).length≤physical u.n := by
  rw [(order a).length_eq]
  exact FiveRoundsWork.small ready.cut.live.1 (fun _ e=>List.mem_range.mp (ready.cut.live.2 e))

theorem importStrip (site : Site t u s M A J x h) (win : Window t u M A J x h.board.newGates)
    (prior : Strip t u x L M J h) (out : Built t u s s₂ M A J x y h j)
    (f : Wide t u y w) : Words t u w L J h.board.newGates := by
  have lo:=win.start
  have hi:=win.stop
  have start:=win.low
  have stop:=win.high
  have off:=prior.post
  have top:=prior.after
  have p:=prior.pre
  have bn:=bounds t u
  have rg:=regions t u
  have b₁:=rg.labels
  have b₂:=rg.bitmap
  have b₃:=rg.flags
  have b₄:=rg.manifest
  have b₅ : key t u.n+2=PortChart.archive t u.n:=rg.terminal
  have fixed (i : Nat) (l : extent t u+physical u.n≤i) (a : i<A) : w.index i=x.index i := by
    exact (f.keep _ (by omega) (.inr l)).trans
      (out.guard.keep _ (by omega) a (.inr (by omega)))
  have d := PortCopyRoster.project (site.deck.move (out.guard.still site.gap))
  refine ⟨(fixed _ (by omega) (by omega)).trans prior.start,
    (fixed _ (by omega) (by omega)).trans prior.past,prior.raw.copy ?_,
    (f.keep _ (by decide) (.inl (by omega))).trans out.cursor.anchor.cursor,
    (fixed _ (by omega) hi).trans win.sentinel,lo,d.keep f lo⟩
  intro i l a
  exact (f.bank l (by unfold physical at stop;omega)).trans
    (out.guard.keep _ (by omega) (by omega) (.inl (by omega)))

#print axioms order
#print axioms importStrip
end PortCopyWalk
