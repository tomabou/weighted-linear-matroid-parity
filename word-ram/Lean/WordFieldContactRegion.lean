import Mathlib.Tactic.Ring
import WordFieldContactPivotRack
import PortSeedRoom
import WordGaugeDeckContact

/-! An explicit finite address assignment for the copied-card and
raw-axis region. The matrices need not fit under any compile-time
constant address; one actual quadratic allocation provides the room. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind ParityCode BoardCalendar ForestLine.Executable
open PortChart.Exit (rack)
open PortChart (queueBase)
open ParityPriceDigits (count)
open PortBill (physical)
open StencilStartup (directory)
open PortGauge
set_option maxRecDepth 8800
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {t : TensorBlocks.Table} {h : PortChart.Exit.Harvest F P}

def region (t : TensorBlocks.Table) (u : Input F P) (h : PortChart.Exit.Harvest F P) : Trim.Region :=
  let N:=physical u.n
  let T:=Reroll.control t u.n+64*N+16
  let C:=T+4*(rack h.board).rows.length
  let L:=C+4*(rack h.board).cols.length
  let B:=T+4*N
  let J:=B+7*h.board.old.length
  let E:=J+7*h.board.new.length
  let X:=E+1
  let Y:=X+(rack h.board).rows.length
  let V:=Y+(rack h.board).cols.length
  let R:=V+1
  let A:=R+N*(h.board.old++h.board.new).length+1
  let D:=A+2*N
  ⟨queueBase t u+N,A,T,C,L,B,J,E,X,Y,V,R,D,D+2*N,queueBase t u,E⟩

theorem placed (axes : (rack h.board).rows.length+(rack h.board).cols.length≤physical u.n) :
    Trim.Placement t u h.board (region t u h) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [region] <;> omega

theorem area (nLarge : 256≤physical u.n)
    (axes : (rack h.board).rows.length+(rack h.board).cols.length≤physical u.n)
    (cards : 2*(h.board.old++h.board.new).length≤physical u.n) :
    (region t u h).S≤directory t u.n+(physical u.n)^2 := by
  let N:=physical u.n
  let o:=h.board.old.length
  let k:=h.board.new.length
  have decks : 2*(o+k)≤N := by simpa only [List.length_append] using cards
  have product := Nat.mul_le_mul_left N decks
  rw [show N*(2*(o+k))=2*(N*(o+k)) by ring] at product
  have ns := Nat.mul_le_mul_left N nLarge
  change N*256≤N*N at ns
  have total : (rack h.board).rows.length+(rack h.board).cols.length≤N := axes
  have eq : Reroll.control t u.n=directory t u.n+41*N := by
    unfold Reroll.control Deck.key N
    omega
  unfold region
  dsimp only
  rw [eq,Nat.pow_two,List.length_append]
  change directory t u.n+41*N+64*N+16+4*N+7*o+7*k+1+
    (rack h.board).rows.length+(rack h.board).cols.length+1+N*(o+k)+1+2*N+2*N ≤ directory t u.n+N*N
  omega

theorem blankForm (X : Ctrl F P)
    (axes : (rack h.board).rows.length+(rack h.board).cols.length≤physical u.n)
    (limit : (region t u h).A≤X.index (StencilPort.header t+1))
    (ctrl : PortTwin.Seed.Control X (Reroll.control t u.n) (region t u h).J (region t u h).E
      (region t u h).M (queueBase t u))
    (data : PortTwin.Seed.blanks (physical u.n) (region t u h).M (region t u h).A
      (region t u h).E X (region t u h).J h.board.newGates)
    (tail : X.index (region t u h).E=(region t u h).J) :
    PortTwin.Seed.Form t u (region t u h).A (region t u h).J X h.board.newGates := by
  have e := (placed (h:=h) (u:=u) (t:=t) axes).last
  have len : h.board.newGates.length=h.board.new.length := by
    simp [ForestLine.Executable.Proposal.newGates,ParityConnect.reserved]
  have eq : (region t u h).J+7*h.board.newGates.length=(region t u h).E := by rw [len,e]
  refine ⟨limit,?_,?_,?_,?_,?_⟩
  · have p:=(placed (h:=h) (u:=u) (t:=t) axes).order
    omega
  · rw [eq]
    unfold region
    dsimp only
    omega
  · rw [eq]
    exact ctrl
  · rw [eq];exact data
  rw [eq];exact tail

#print axioms placed
#print axioms area
#print axioms blankForm
end WordRAM.FieldCPU.ContactSeed
