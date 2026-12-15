import WordFieldRestartStanding
import WordWakeAccount

namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after)
open PortBill (physical)
open PortController (grand)
open WordOrbit.Address (initial axes)
open WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRAM.Native.Bias.Account.Rise (beginAt startCount)
open WordRAM.Native.Consult.Track.Flow.Fuse.Counter (Numbers)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open StencilStartup (directory)
open StencilPort (header)
open RollCode (Tape pack)
open WordAudit.Clock.Agenda.Send (Packet Arrival)
set_option maxRecDepth 8500
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b K f n pc : Nat} {H : File b} {Y : Mem b} {C : Codec F f}
  {prog : List Code} {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F}

theorem arrival (en : Enabled T sc u (after c))
    (f : Fresh sc u c H (highRows u) (highWidth u) K)
    (hist : History H.main (after c).book (physical u.n))
    (fr : SignedFrame H.main Y) (dim : Small b (physical u.n+1))
    (live : Low32.Chrono.Relay.Live Y (physical u.n) (after c).line.desk.s)
    (wire : Low32.Chrono.Tint.Entry.Wired Y (after c).line.desk.s)
    (nums : Numbers Y (after c) (axes (after c)).length)
    (geo : WordField.Model (after c).line (initial (after c)) (axes (after c)).length S)
    (dir : Pane.Directory b n (directory T u.n) (physical u.n) X (after c).line (initial (after c)))
    (sealKeep : FieldCPU.Seal.kept (directory T u.n) (physical u.n) u X)
    (buf : StencilRelink.Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X)
    (st : Start prog u (pack x X pc) n)
    (atlas : WordAudit.Clock.Agenda.Shelf.Atlas (lower b C (pack x X pc)) (directory T u.n) (physical u.n) (grand u))
    (blank : x.result=[])
    (fit : prog.length≤n)
    (high : directory T u.n+physical u.n*physical u.n≤X.ix (header T+1)) :
    Arrival C prog T sc u pc K (after c) (state C {H with main:=Y} (pack x X pc)) (beginAt c) n ∧
      beginAt c≤46*grand u+2 := by
  obtain ⟨V,M,root,standing,light,roles,mark,history,routes⟩:=signedReady en f hist fr dim live wire
  obtain ⟨rd,_,_,act⟩:=(WordRelative.Source.cycle c).2.2.2.2
  have cnt : (axes (after c)).length≤6*grand u:=(rd.state.bounded act).2
  have h : 27≤X.ix (header T+1) := by
    have q : 27≤header T := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    unfold directory at high
    omega
  have few : (axes (after c)).length≤physical u.n := by have z:=WordAudit.sizes en.legal;omega
  refine ⟨⟨x,{H with main:=Y},X,initial (after c),S,WordRAM.Native.Bias.Pay.Cycle.donor Y (Reentry.origin c),V,M,(fun _=>0),(axes (after c)).length,
    rfl,?_,nums,cnt⟩,startCount c⟩
  exact ⟨⟨en,dir,geo,few,sealKeep,h,light,roles.rows,roles.active⟩,⟨f.openAt.hit,f.openAt.blk,f.openAt.dig,f.openAt.constants⟩,roles,mark,standing,root,
    buf,st,blank,fit,high,atlas,history,routes⟩

#print axioms arrival
end WordRAM.FieldCPU.Restart
