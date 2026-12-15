import BoardFluxRoll
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)



structure Replay (a : h.Contact sc u) (M : Nat→Nat→F) (v : Nat→Lex P)
    (g : Tray F) (N : Nat→Nat→F) : Prop where
  vault : Vault sc u g (reserve h.board)
  layout : g.axes=(rack h.board).axes
  shell : (grove a).Shell N
  fees : Tight h.board.amount (amt h.board v) N
  book : Grid a N v
  agree : Tucked h.board v N g
  fixed : KeptRaw h M N v

variable (rep : Replay a M v g N)

include a pkt
theorem replayStart (zero : Zero (B) v) (stable : Stable (B) M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes) :
    Replay a M v (rack (B)) (imageOf (B) v M) := by
  refine ⟨a.vault,rfl,imageShell a pkt zero busy p stable,Flow.closed _ _ _,
    imageGrid a pkt zero,framed a pkt stable,?_⟩
  intro x y raw tie _
  have nz := imageSpec.mpr ⟨tie,raw⟩
  rcases raw with ⟨r,c,o,_⟩|⟨r,c,o,_⟩
  · exact .inl ⟨r,c,o,by rw [imageSym];exact nz⟩
  exact .inr ⟨r,c,o,nz⟩

include rep
theorem replayTurn (mk : k∈(B).new) (pv : Pivot g (W) k r) :
    Replay a M v (clear g (W) k r)
      (Flow.turn (B).amount (amt (B) v) ((B).zones k) N (tip (W) k) r) := by
  have e := Reopen.Gauge.done rep.vault pv
  have shape:=rate a pkt mk pv
  have inside:=receiverMark a mk pv
  refine ⟨e.2.1.vault,e.1.axes.trans rep.layout,rep.shell.shift mk inside shape,
    Flow.closed _ _ _,Grid.step a pkt rep.book rep.shell rep.fees mk inside shape,
    Tucked.rolled a pkt mk rep.vault pv rep.fees rep.agree rep.layout,?_⟩
  intro x y raw fee same
  have lock : (grove a).Freeze x y := same
  have live := rep.fixed raw fee same
  rcases live with ⟨r,c,o,ne⟩|⟨r,c,o,ne⟩
  · refine .inl ⟨r,c,o,?_⟩
    have rev : (grove a).Freeze y x :=
      fun i mi=>⟨(same i mi).1.symm,(same i mi).2.2,(same i mi).2.1⟩
    have back : (B).amount y x=amt (B) v y+amt (B) v x :=
      by rw [reflectSep,fee,AddCommMonoid.add_comm]
    exact fun z=>ne ((Garden.still rep.shell mk shape rev back).symm.trans z)
  exact .inr ⟨r,c,o,fun z=>ne ((Garden.still rep.shell mk shape lock fee).symm.trans z)⟩

theorem replayVisit (k : Nat) :
    ∃A,Replay a M v (visit (W) (selector h) g k) A := by
  by_cases mk : k∈(B).new
  · unfold visit
    cases selector h g k with
    | none => exact ⟨_,rep⟩
    | some r =>
      dsimp only
      split
      next hit=>exact ⟨_,replayTurn a pkt rep mk (Reopen.Gauge.test.mp hit)⟩
      exact ⟨_,rep⟩
  rw [show visit (W) (selector h) g k=g from Spine.untouched mk]
  exact ⟨_,rep⟩

theorem replayTrail (xs : List Nat) :
    ∃A,Replay a M v (traverse (W) (selector h) g xs) A := by
  induction xs generalizing g N with
  | nil => exact ⟨_,rep⟩
  | cons k xs ih =>
    obtain ⟨A,step⟩:=replayVisit a pkt rep k
    exact ih step
end Boundary


#print axioms Boundary.replayTrail
end PortChart.Exit
