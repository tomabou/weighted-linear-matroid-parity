import PortChartEscrowRun
import PortChartChargeStart
import PortLaunchArmed

/-! From the real sorted startup bank to the complete first same-clock search, including the local signed stopping invariant. The accumulator reads the physical input values and uses no price certificate or external successor. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open PortWeighted (Started)
open PortLaunch (frontline desk)
open TensorBlocks (Table)
variable {D : Job F P} {T : Table} {y : Ctrl F P} {program : Cmd}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def initial (u : Input F P) (y : Ctrl F P) : Books P where
  cs := []
  link := fun _ => (0,0)
  sets := fun _ _=>false
  q := fun _=>0
  p := atRAM u y

theorem deposit (h : Started T program D y) :
    Escrow D.sc D.u (desk D.u D.sc T y) (fun _=>none) (initial D.u y) := by
  have signed := h.fresh.signed
  have allPrices (i : Nat) : (desk D.u D.sc T y).s.g.h i =
      height (initial D.u y).sets [] (initial D.u y).p (initial D.u y).q i := by
    change atRAM D.u y i=atRAM D.u y i-0
    grind
  refine ⟨⟨(PortLaunch.startCost h).1,⟨fun _ m=>by contradiction,fun _ m=>by contradiction⟩,
      List.nodup_nil,?_,fun _ m=>by contradiction,fun _ m=>by contradiction,
      fun _ m=>by contradiction,fun _ _ m=>by contradiction⟩,
    ?_,fun _ m=>by contradiction,
    ⟨fun _ m=>by contradiction,fun _ m=>by contradiction,fun i _=>allPrices i,?_⟩,
    fun i _ _=>allPrices i⟩
  · intro e he
    obtain ⟨j,rfl⟩ := PortPivot.aligned D.even e he
    change 2*j/2=(2*j+1)/2
    omega
  · rw [PortLaunch.shelfRead h]
    simpa only [ForestLine.Executable.Shelf.rows,List.append_nil,initial] using bankPairs signed
  · unfold ForestLine.CutShear.Feasible
    rw [PortLaunch.shelfRead h]
    exact bankDF signed

theorem search (h : Started T program D y) :
    let s := frontline D.u D.sc T y
    let z := s.run.last
    let w := (initial D.u y).run s
    z.Armed D.sc (normalized D.u) D.u.rows (ends (graph D.u)) ∧
    Escrow D.sc D.u z.desk z.mark w ∧
    Feasible D.sc D.u z.desk.shelf.B z.desk.shelf.N z.desk.shelf.D z.desk.shelf.E
      z.desk.shelf.M z.desk.shelf.K w.sets w.q w.cs w.p := by
  let s := frontline D.u D.sc T y
  have ar := PortLaunch.launchArmed h
  have start : Escrow D.sc D.u s.desk s.mark (initial D.u y) := deposit h
  exact ⟨ar.last,start.run ar,start.finish ar⟩

theorem sorted (h : PortLaunch.Sorted T D y) :
    let s := frontline D.u D.sc T y
    let z := s.run.last
    let w := (initial D.u y).run s
    z.Armed D.sc (normalized D.u) D.u.rows (ends (graph D.u)) ∧
    Escrow D.sc D.u z.desk z.mark w ∧
    s.run.scans≤2*span D.u+2 ∧ z.width≤5*span D.u+2 ∧
      s.run.queries≤(2*span D.u+2)*(5*span D.u+2) := by
  have h₁ := search h.start
  exact ⟨h₁.1,h₁.2.1,(PortLaunch.noClock h.start).2⟩

#print axioms deposit
#print axioms search
#print axioms sorted
end Exit
end PortChart
