import WordLapseEpisode
import WordReleaseLateGeometry
import WordGaugeOutput

namespace WordAudit.Clock.Agenda.Send.High.Lapse
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RollKernel (Recipe)
open RollCode (Tape pack)
open PortBill (physical)
open PortController (grand)
open StencilStartup (directory)
open StencilPort (header)
open StencilRelink (Buffer)
open FieldCPU (state Start)
open ParityRectRun (jump)
open PortChart (tape)
open Probe (index)
open WordAudit.Schur (parent plan wayPoint)
open WordOrbit.Stamp
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {b f k n n' m top K i p q:Nat} {u:ParityCode.Input F P} {sc:Scalars P} {x y:Sheet F P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ:State b f} {H Y:File b}
  {U:RollCode.Tape F} {v:Ctrl F P} {name:Nat→Nat} {S:FiveStore.Store F}
  {V:WordRAM.Store} {M:Nat→Int} {bill:Bill} {tx:WordAudit.Tick F P}
  {amt:ParityPrice.Lex P} {ticket:PortChart.Exit.Pocket F P}

local notation "nn" => physical u.n
local notation "P₀" => parent x.pre.line x.book i

/-- Turn the native release's actual output memory and price receipts into the
entry ABI of the post-release field and roster routines. -/
theorem postFlagsOfRun (a:Recipe .rect (2*k) (4*k+1)) (ep:Episode sc u x y bill i tx amt ticket)
    (oldDir:Pane.Directory b n (directory a.tab u.n) nn U x.line name)
    (oldSeal:FieldCPU.Seal.kept (directory a.tab u.n) nn u U)
    (atlas:WordAudit.Clock.Agenda.Shelf.Atlas σ (directory a.tab u.n) nn (grand u))
    (axes:∀i∈x.line.desk.shelf.axes,i<nn ∧ name i<nn)
    (len:x.line.desk.shelf.axes.length≤nn)
    (nn₀:2≤nn) (more:n≤n') (cap:Small b n') (width:Small b ((directory a.tab u.n)+64*nn))
    (seen:∀i,Small b i→((directory a.tab u.n)+11*nn ≤ i ∧ i < (directory a.tab u.n)+16*nn ∨ (directory a.tab u.n)+63*nn ≤ i ∧ i < (directory a.tab u.n)+64*nn) → index σ i=U.ix i)
    (kept:∀i,Small b i→(directory a.tab u.n)+11*nn ≤ i → i < (directory a.tab u.n)+64*nn→(i < (directory a.tab u.n)+60*nn∨(directory a.tab u.n)+62*nn ≤ i)→(tape v).ix i=index σ i)
    (endSt:Start prog u (jump v p) n')
    (buffer:Buffer a.tab S nn (FiveBound.width u.n) (directory a.tab u.n) (tape v))
    (high:(directory a.tab u.n)+nn*nn≤(tape v).ix (header a.tab+1))
    (field:WordField.Model x.pre.line name top S)
    (enrolled:Enrolled a.tab u sc x y V M m K top Y)
    (saved:WordAudit.Schur.Scratch.Saved Y.main x i P₀ (wayPoint ep.real amt).2 (wayPoint ep.real amt).1)
    (al:WordAudit.Schur.Scratch.Alias Y.main x.pre.line name)
    (side:get Y.main .gram 8 14 P₀=if P₀∈(plan ep.real amt).desk.shelf.rows then 0 else 1)
    (run:Run C I prog ⟨σ,H⟩ (.step (state C Y (jump v p))) q)
    (empty:σ.out=[]) {zone:Nat→Prop} (flow:Native.Flow.Good b zone 0 prog)
    (outside:¬zone (idx b p).val) :
    PostFlags a C prog u sc x y bill i tx amt ticket ep v (tape v) Y name S V M p n' top m K := by
  obtain ⟨dir,vault,arena⟩:=WordAudit.Schur.lateGeometry (C:=C) (v:=v) (pc:=p)
    oldDir oldSeal atlas axes len nn₀ more cap width seen kept endSt.moves.2
  have out := Native.Flow.output flow run outside
  have blank : v.result=[] := List.map_eq_nil_iff.mp (out.trans empty)
  exact ⟨endSt,blank,buffer,high,dir,field,arena,vault,enrolled,saved,al,side⟩

#print axioms postFlagsOfRun
end WordAudit.Clock.Agenda.Send.High.Lapse
