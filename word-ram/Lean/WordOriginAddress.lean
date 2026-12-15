import WordOriginRecover
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

open WordAudit (blockWidth blockCount blockDims)
open WordRoll.Buckets (rate)

open WordRoll.Buckets (freeBound)

open WordRoll.Buckets (ReadyO shiftStart shiftEnd freeO revalueFree recoverO)
variable {A B E : File b}

theorem fromContact (h : Closed T sc u s X H name Q V M m R w K t) :
    Slot sc M V (desc w (grand u)) m Q.origin s.line.desk.s.origin (Pulse.delta sc u s) :=by
  obtain ⟨en,role,ot,owner,p⟩:=h.roster
  refine ⟨p.base.live,p.base.main,?_⟩
  intro z;rw [p.base.dig]
  unfold desc
  split
  · simp only [Option.map_some,Option.getD_some]
    exact Pulse.read h.ready h.touch p (by omega)
  rfl

def pinOrigin : Cmd := .store .gram (WordWide.lit 13) .zero (.reg .labels) (.reg .old)

theorem pin (front tail : List Code) (pc : Small b front.length)
    (e : ReadyO ot c G E L₀ dec R w K) :
    ∃B, Native.Run C I (front++[.execute false pinOrigin]++tail) (atPC σ E front.length)
      (.step (atPC σ B (front.length+1))) 32 ∧ ReadyO ot c G B L₀ dec R w K ∧
      get B.main .gram 13 0 1=(remaining (contactAt c).x.harvest u+1:Nat):=by
  let a:=remaining (contactAt c).x.harvest u+1
  let g:=put E.main .gram 13 0 1 a
  let D:={E with main:=g}
  have x : Exec E.main E.env pinOrigin g 31:=
    .store (e.reg.fixed.literal 13 (by decide)) zero_read
      (var_read (show atReg E.env .labels (1:Nat) from e.reg.fixed.one)) (var_read e.reg.src)
  have t₀:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=E) (cmd:=pinOrigin)
    (pc.down (show front.length+0≤front.length by omega))
    (WordBootCell.embedded front [.execute false pinOrigin] tail 0 (by decide)) x
  have s:=e.reg.fixed.space.down (show 13≤66 by decide)
  have u1:=e.reg.fixed.space.down (show 1≤66 by decide)
  have same : Ingest.Same E.main g 13 1 1:=.add (j:=0) (i:=0) .id (by decide) _
  obtain ⟨v,z,tab,zero,orig,rows⟩:=e.slots
  refine ⟨D,.one t₀,
    ⟨⟨⟨e.reg.src,e.reg.dst,e.reg.blk,e.reg.dig⟩,e.reg.fixed⟩,⟨e.dir.zero,e.dir.addr,?_,e.dir.bound⟩,?_,e.raw,v,z,
    ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,zero,orig,rows⟩,
    written s small_zero u1 e.reg.src.fit⟩
  · intro i mi
    exact (same.gr _ s _ _ small_zero (by decide)).trans (e.dir.row _ mi)
  · intro p sp ne nz i j sj
    exact (same.gr _ sp _ _ sj (.inl ne)).trans (e.keep p sp ne nz _ _)
  intro i mi
  change get g .digit _ _ _=_
  unfold get;rw [same.other _ (by decide)];exact tab.main _ mi

#print axioms pin
#print axioms fromContact
end WordRAM.FieldCPU.Gift

