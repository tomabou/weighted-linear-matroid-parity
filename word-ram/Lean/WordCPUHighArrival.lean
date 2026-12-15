import WordTurnAccount

namespace WordAudit.Clock.Agenda.Send.High
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable PortChart.Exit
open PortBill (physical)
open StencilStartup (directory)
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {sc : Scalars P} {x : PortChart.Exit.RoundState.Rotor.Sheet F P}
  {b f pc K m n baseHi : Nat} {C : Codec F f} {s : Machine b f}
  {prog : List Code} {T : TensorBlocks.Table}

theorem Arrival.ofBase
    (a : Send.Arrival C prog T sc u pc K x s m n)
    (water : baseHi≤directory T u.n+physical u.n*physical u.n) :
    High.Arrival C prog T sc u pc K x s m n baseHi := by
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D,top,e,pkt,num,cnt⟩:=a
  exact ⟨ctrl,H,X,name,S,Q,V,M,D,top,e,pkt,num,cnt,water.trans pkt.baseHigh⟩

#print axioms Arrival.ofBase
end WordAudit.Clock.Agenda.Send.High
