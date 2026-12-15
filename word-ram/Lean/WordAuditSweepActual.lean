import WordAuditSweepCycle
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

theorem startAt (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (lim:Limits tab pc n w N D B top) (endAt:stop≤n)
    (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+xs.length*fee tab w)) (ord:Plan H.main 0 xs)
    (a:Installed H.main N s name) (c:Const H.env) (dim:atReg H.env .terms N)
    (model:WordField.Model s name top S) (tree:Table b B N X) (buf:Buffer tab S N w D X)
    (subset:xs⊆s.desk.shelf.axes) (trail:Pass sc u book s xs z):
    ∃Y T J k,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤3+limit tab w N xs.length ∧
      Rig prog tab b stop (n+xs.length*fee tab w) w N D B xs.length top ctrl u z name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck s xs)) 0 (2*xs.length) ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ J.main=H.main ∧ J.aux=H.aux:=by
  have atHead:Node prog pc (.compute false .ti .zero):=
    loc.unit.line 0 (show 0<64 by decide)
  obtain ⟨l,init,le⟩:=setSigned (ctrl:=ctrl) (X:=X) (H:=H) (C:=C) (I:=env C u weights)
    (loc.fit.down (by omega)) atHead Reads.zero
  have step:=lim.port
  have r:Rig prog tab b (pc+1) n w N D B 0 top ctrl u s name X S (save H .ti 0):=
    ⟨model,a,⟨⟨c.one,c.neg,c.space⟩,dim,one_bound small_zero⟩,tree,buf,
      stepPC (j:=0) boot (by omega)⟩
  obtain ⟨Y,T,J,k,run,le',post,paid,frame,fix,main,aux⟩:=
    cycleRun C weights loc lim endAt r sp ord subset trail
  rw [Nat.zero_add] at post
  exact ⟨Y,T,J,_,init.append run,Nat.add_le_add le le',post,paid,frame,fix,main,aux⟩

theorem actual (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (lim:Limits tab pc n w N D B top) (endAt:stop≤n)
    (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+x.line.width*fee tab w)) (ord:Plan H.main 0 (Sweeper.order x.line))
    (a:Installed H.main N x.line name) (c:Const H.env) (dim:atReg H.env .terms N)
    (model:WordField.Model x.line name top S) (tree:Table b B N X) (buf:Buffer tab S N w D X)
    (r:RoundState.Rotor.Ready sc u x) (idle:x.line.next=none) (off:x.line.desk.meet=none):
    ∃Y T J k,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤3+limit tab w N x.line.width ∧
      Rig prog tab b stop (n+x.line.width*fee tab w) w N D B x.line.width top ctrl u x.pre.line name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck x.line (Sweeper.order x.line)))
        0 (2*x.line.width) ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ J.main=H.main ∧ J.aux=H.aux:=by
  have closed:=r.silence idle off
  have calm:=r.state.mounted.st.armed.ready.live.missed (r.state.closedTests closed).1
  have trail:=Sweeper.pass r.state.mounted.st calm (Sweeper.order x.line)
  have perm:(Sweeper.order x.line).Perm x.line.desk.shelf.axes:=List.mergeSort_perm _ _
  have len:(Sweeper.order x.line).length=x.line.width:=perm.length_eq
  rw [←len] at sp ⊢
  exact startAt C weights loc lim endAt boot sp ord a c dim model tree buf perm.subset trail

#print axioms startAt
#print axioms actual
end WordAudit.Sweep
