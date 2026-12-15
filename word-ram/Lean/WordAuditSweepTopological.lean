import WordAuditSweepActual
import WordAuditSweepCanonical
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

theorem transfer (t:Pass sc u book s xs z) (v:Pass sc u book s (Sweeper.order s) y)
    (p:xs.Pairwise (Canonical.before s)) (perm:xs.Perm s.desk.shelf.axes)
    (a:Station sc u s book) (m:WordField.Model z name top S):
    WordField.Model y name top S:=by
  have eq:y.desk.shelf.M=z.desk.shelf.M:=by
    rw [Canonical.realization t,Canonical.realization v]
    exact Canonical.agree a (Canonical.topology a) p ((Sweeper.scheduling s).2.trans perm.symm) _
  have ax:y.desk.shelf.axes=z.desk.shelf.axes:=
    v.structural.2.2.2.1.trans t.structural.2.2.2.1.symm
  have live:WordField.live y=WordField.live z:=by unfold WordField.live;rw [ax]
  have own:WordField.Rules y name=WordField.Rules z name:=by
    unfold WordField.Rules PortChart.Exit.owns
    rw [live,v.structural.2.1,t.structural.2.1,v.structural.1,t.structural.1]
  refine ⟨⟨?_,?_⟩,?_,m.blank,?_⟩
  · rw [live];exact m.lt
  · rw [live];exact m.inj
  · unfold WordField.Match
    rw [live,eq];exact m.eq
  rw [own];exact m.own

theorem Installed.pass (a:Installed H.main N s name) (t:Pass sc u book s xs z):
    Installed H.main N z name:=by
  induction t with
  | stop=>exact a
  | more v _ ih=>exact ih (a.after v)

theorem topological (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (lim:Limits tab pc n w N D B top) (endAt:stop≤n)
    (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+x.line.width*fee tab w)) (ord:Plan H.main 0 xs)
    (topo:xs.Pairwise (Canonical.before x.line)) (perm:xs.Perm x.line.desk.shelf.axes)
    (a:Installed H.main N x.line name) (c:Const H.env) (dim:atReg H.env .terms N)
    (model:WordField.Model x.line name top S) (tree:Table b B N X) (buf:Buffer tab S N w D X)
    (r:RoundState.Rotor.Ready sc u x) (idle:x.line.next=none) (off:x.line.desk.meet=none):
    ∃Y T J k,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤3+limit tab w N x.line.width ∧
      Rig prog tab b stop (n+x.line.width*fee tab w) w N D B x.line.width top ctrl u x.pre.line name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck x.line xs)) 0 (2*x.line.width) ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ J.main=H.main ∧ J.aux=H.aux:=by
  have closed:=r.silence idle off
  have st:=r.state.mounted.st
  have calm:=st.armed.ready.live.missed (r.state.closedTests closed).1
  have trail:=Sweeper.pass st calm xs
  have original:=Sweeper.pass st calm (Sweeper.order x.line)
  have len:xs.length=x.line.width:=perm.length_eq
  rw [←len] at sp ⊢
  obtain ⟨Y,T,J,k,run,bill,rig,paid,fr,fix,main,aux⟩:=
    startAt C weights loc lim endAt boot sp ord a c dim model tree buf perm.subset trail
  have aligned:=a.pass original
  rw [←main] at aligned
  exact ⟨Y,T,J,k,run,bill,⟨transfer trail original topo perm st rig.model,aligned,
    rig.cue,rig.tree,rig.buf,rig.start⟩,paid,fr,fix,main,aux⟩

#print axioms topological
end WordAudit.Sweep
