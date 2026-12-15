import WordClockRestartGrid
import WordCPUHighArrival
namespace WordAudit.Clock.Agenda.Send
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable PortChart.Exit
open PortBill (physical)
open StencilStartup (directory)
open RollCode (pack)
open WordRAM.FieldCPU (state)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 8300

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : ParityCode.Input F P} {sc : Scalars P} {x : PortChart.Exit.RoundState.Rotor.Sheet F P}
  {b f pc K m n dest : Nat} {C : Codec F f} {s : Machine b f}
  {prog : List Code} {T : TensorBlocks.Table}

theorem Arrival.hop (a : Arrival C prog T sc u pc K x s m n)
    (I:InputROM b f) (jump:prog.getD pc (.ordinary .abort)=.ordinary (.jump dest))
    (small:Small b pc) (next:dest≤prog.length) :
    ∃t, Run C I prog s (.step t) 1 ∧
      High.Arrival C prog T sc u dest K x t m n (directory T u.n+physical u.n*physical u.n):=by
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D,top,rfl,pkt,num,cnt⟩:=a
  have j:=WordBootAuxCPU.jumpAt (C:=C) (H:=H) (σ:=lower b C (pack ctrl X pc)) (I:=I) small jump
  have st:=Consult.Track.startAt (p:=dest) pkt.start (Nat.le_refl _) (next.trans pkt.fits)
  refine ⟨state C H (pack ctrl X dest),?_,High.Arrival.ofBase ?_ (Nat.le_refl _)⟩
  · exact .one j
  · refine ⟨ctrl,H,X,name,S,Q,V,M,D,top,rfl,?_,num,cnt⟩
    exact ⟨pkt.en,pkt.cfg,pkt.roles,pkt.mark,pkt.live,pkt.root,pkt.bf,st,pkt.blank,
      pkt.fits,pkt.baseHigh,
      ⟨pkt.atlas.okay,pkt.atlas.small,pkt.atlas.room,pkt.atlas.data⟩,pkt.history,pkt.routes⟩

theorem Arrival.hopAt (a : Arrival C prog T sc u pc K x s m n)
    (I:InputROM b f) (spot:FieldCPU.Repair.Reseat.At pc [.ordinary (.jump dest)] prog)
    (small:Small b prog.length) (next:dest≤prog.length) :
    ∃t, Run C I prog s (.step t) 1 ∧
      High.Arrival C prog T sc u dest K x t m n (directory T u.n+physical u.n*physical u.n):=by
  obtain ⟨front,back,pcEq,layout⟩:=spot
  have cap:pc≤prog.length:=by rw [layout,List.length_append,pcEq];exact Nat.le_add_right .. 
  apply a.hop I _ (small.down cap) next
  rw [pcEq,layout,←List.append_assoc]
  exact WordBootCell.embedded front [.ordinary (.jump dest)] back 0 (show 0<1 by decide)

#print axioms Arrival.hopAt
#print axioms Arrival.hop
end WordAudit.Clock.Agenda.Send
