import WordSpotBoundary
import WordWakeAccount
import WordFieldContactCopyHistory
import WordGiftWatermark

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (Good boot seed)
open PortController (grand)
open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open RollCode (Tape pack)
open WordRAM.Native.Bias.Pay.Cycle (Rooted)
open WordRAM.Native.Consult.Track.Flow (Flags)
open WordRAM.Native.Consult.Track.Flow.Grow (Standing)
open WordRAM.Native.Consult.Track.Flow.Fuse.Counter (Numbers)
open WordRAM.Native.Consult.Roster (Slots)
open WordRAM.Native.Reentry (ReadyFile)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRAM.Native.Low32.Chrono.Tint.Marker (Stored)
open WordAudit.Clock.Agenda.Send (Packet Arrival)
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T : TensorBlocks.Table} {ok : Good T sc u (boot T sc u)}
  {b f pc K m n : Nat} {C : Codec F f} {prog : List Code}
  {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F} {H : File b}
  {Q : Slots} {V : Store} {M : Nat→Int} {D : Nat→Nat}

theorem coldPacket (en : Enabled T sc u (seed ok).x)
    (cfg : ReadyFile H m)
    (light : Consult.Cross.Light H sc u (seed ok).x V M m (highRows u) (highWidth u) K Q D)
    (root : Rooted T sc u (seed ok).x V M m H)
    (standing : Standing H sc u (seed ok).x V M m Q.origin)
    (flags : Flags H.main (physical u.n) (seed ok).x.line.desk)
    (marked : Stored H.main (seed ok).x.line)
    (hist : History H.main (seed ok).x.book (physical u.n))
    (nums : Numbers H.main (seed ok).x (PortController.span u))
    (dir : Pane.Directory b n (directory T u.n) (physical u.n) X (seed ok).x.line id)
    (buf : StencilRelink.Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X)
    (geo : WordField.Model (seed ok).x.line id (PortController.span u) S)
    (sealKeep : Seal.kept (directory T u.n) (physical u.n) u X)
    (st : Start prog u (pack x X pc) n)
    (atlas : WordAudit.Clock.Agenda.Shelf.Atlas (lower b C (pack x X pc)) (directory T u.n) (physical u.n) (grand u))
    (blank : x.result=[]) (fit : prog.length≤n)
    (high : directory T u.n+physical u.n*physical u.n≤X.ix (header T+1)) :
    Arrival C prog T sc u pc K (seed ok).x (state C H (pack x X pc)) m n := by
  have g : PortController.span u=2*grand u:=(PortController.totalColumns u en.even).symm
  have low : 27≤X.ix (header T+1) := by
    have h:27≤header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    unfold directory at high
    omega
  have small : PortController.span u≤physical u.n := by
    obtain ⟨_,q,_⟩:=WordAudit.sizes en.legal
    omega
  exact ⟨x,H,X,id,S,Q,V,M,D,PortController.span u,rfl,
    ⟨⟨en,dir,geo,small,sealKeep,low,light,flags.rows,flags.active⟩,cfg,flags,marked,standing,root,
      buf,st,blank,fit,high,atlas,hist,Low32.Chrono.Record.start ok⟩,
    nums,by omega⟩

#print axioms coldPacket
end WordRAM.FieldCPU.Cold
