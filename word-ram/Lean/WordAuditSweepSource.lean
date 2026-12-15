import WordAuditSweepTopological
import WordAuditSweepSchedule
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}
open PortChart.Exit.Sweeper (Cue)
open StencilRelink (Buffer Frame)
open FieldCPU (Start env)
open StencilShearOne (fee cmd)
variable {S T:FiveStore.Store F} {tab:TensorBlocks.Table} {q:Cue}
  {w ret:Nat} {u:Input F P} {sc:Scalars P} {weights:Ix b→Word b}
open WordAudit.Pairs.Build (at8)
variable {stop:Nat}
open ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper (Visit Pass)
open WordAudit.Schur (field)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {s y z:Frontline F P} {book:Books P}
  {name:Nat→Nat} {xs:List Nat} {a top:Nat}

variable {x:RoundState.Rotor.Sheet F P}

def source (tab:TensorBlocks.Table) (pc stop:Nat):List Native.Code:=
  Forest.code pc++block tab (pc+24) stop

structure Image (b:Nat) (tab:TensorBlocks.Table) (pc stop:Nat) (prog:List Native.Code):Prop where
  schedule:Site prog b pc (Forest.code pc)
  visit:Layout b tab (pc+24) stop prog

theorem assembled (tab:TensorBlocks.Table) (front back:List Native.Code)
    (bound:Small b (front.length+88)):
    Image b tab front.length stop (front++source tab front.length stop++back):=by
  have eq:(front++Forest.code front.length).length=front.length+24:=by rw [List.length_append];rfl
  constructor
  · refine ⟨bound.down (show front.length+24≤front.length+88 by omega),?_⟩
    intro i lt
    simp only [source,List.append_assoc,List.getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left lt]
  have body:=build (b:=b) (stop:=stop) tab (front++Forest.code front.length) back (by rw [eq];exact bound)
  rw [eq] at body
  simpa only [source,List.append_assoc] using body

def tariff (tab:TensorBlocks.Table) (w N len:Nat):=
  Forest.charge N+(3+limit tab w N len)

theorem execute (C:Codec F f) (weights:Ix b→Word b)
    (loc:Image b tab pc stop prog) (lim:Limits tab (pc+24) n w N D B top) (endAt:stop≤n)
    (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+x.line.width*fee tab w))
    (a:Installed H.main N x.line name) (active:Chrono.Present H.main N x.line.desk.shelf.axes)
    (c:Const H.env) (dim:atReg H.env .terms N)
    (model:WordField.Model x.line name top S) (tree:Table b B N X) (buf:Buffer tab S N w D X)
    (r:RoundState.Rotor.Ready sc u x) (idle:x.line.next=none) (off:x.line.desk.meet=none):
    ∃Y T J k xs,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤tariff tab w N x.line.width ∧
      Rig prog tab b stop (n+x.line.width*fee tab w) w N D B x.line.width top ctrl u x.pre.line name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck x.line xs)) 0 (2*x.line.width) ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ Forest.Patch H.main J.main ∧ J.aux=H.aux ∧
      xs.Pairwise (Canonical.before x.line) ∧ xs.Perm x.line.desk.shelf.axes ∧ x.line.width≤N:=by
  obtain ⟨U,xs,⟨j,prep,cost⟩,ready⟩:=Forest.schedule (ctrl:=ctrl) (X:=X)
    C (env C u weights) loc.schedule a r.state.mounted.st active c dim
  have meta₀:=ready.frame.retain c.space a
  have first:=lim.port
  have start:Start prog u (pack ctrl X (pc+24)) n:=stepPC (j:=0) boot (by omega)
  obtain ⟨Y,T,J,k,run,pay,rig,paid,fr,fix,main,aux⟩:=
    topological C weights loc.visit lim endAt start sp ready.plan ready.topo ready.perm meta₀
      ready.ready ready.dim model tree buf r idle off
  have patch:Forest.Patch H.main J.main:=by rw [main];exact ready.frame
  have len:xs.length=x.line.width:=ready.perm.length_eq
  exact ⟨Y,T,J,_,xs,prep.append run,Nat.add_le_add cost pay,rig,paid,fr,fix,patch,aux.trans ready.aux,
    ready.topo,ready.perm,len ▸ ready.fee⟩

#print axioms assembled
#print axioms execute
end WordAudit.Sweep
