import WordAuditSweepAdvance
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

theorem concat (v:Visit sc u book s i y) :
    WordField.code F name (Sweeper.deck s (i::xs))=
      WordField.code F name (Sweeper.deck s [i]) ++ WordField.code F name (Sweeper.deck y xs):=by
  rw [Sweeper.deckEq v.structural.1 v.structural.2.1]
  simp only [Sweeper.deck]
  cases h:Sweeper.stage s i <;>rfl

def each (tab:TensorBlocks.Table) (w N:Nat):=load remaining+16+visitCost tab w N
def limit (tab:TensorBlocks.Table) (w N len:Nat):=len*each tab w N+(load remaining+5)

theorem cycleRun (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (lim:Limits tab pc n w N D B top) (endAt:stop≤n)
    (p:Rig prog tab b (pc+1) n w N D B j top ctrl u s name X S H)
    (sp:Small b (n+xs.length*fee tab w)) (ord:Plan H.main j xs)
    (subset:xs⊆s.desk.shelf.axes) (trail:Pass sc u book s xs z):
    ∃Y T J k,Run C (env C u weights) prog (state C H (pack ctrl X (pc+1)))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤limit tab w N xs.length ∧
      Rig prog tab b stop (n+xs.length*fee tab w) w N D B (j+xs.length) top ctrl u z name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck s xs)) 0 (2*xs.length) ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ J.main=H.main ∧ J.aux=H.aux:=by
  induction trail generalizing j S H X n with
  | stop=>
    obtain ⟨k,run,cost⟩:=guard (ctrl:=ctrl) (X:=X) C (env C u weights) loc ord p.cue
    simp only [ite_true] at run
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    exact ⟨_,_,_,k,run,by simpa only [limit,Nat.zero_mul,Nat.zero_add] using cost,
      p.shift endAt,WordField.Counted.nil _ _,FrameId p.buf,⟨fun _ _=>rfl⟩,rfl,rfl⟩
  | @more s y z i xs v rest ih=>
    have big:=lim.port
    rw [List.length_cons,Nat.succ_mul] at sp
    obtain ⟨l,test,wait⟩:=guard (ctrl:=ctrl) (X:=X) C (env C u weights) loc ord p.cue
    simp only [List.cons_ne_nil,ite_false] at test
    have rd:=ord.2 0 i rfl
    have ax:=subset List.mem_cons_self
    obtain ⟨A,U,K,m,cell,bill,yRig,issued,frame₁,fix₁,keep⟩:=
      oneVisit C weights loc lim (p.shift (ret:=pc+2) (by omega)) (sp.down (by omega)) rd ax v
    have sz:Small b (j+1):=(ord.test p.cue).2.down (by rw [List.length_cons];omega)
    obtain ⟨k,next,cost,cur⟩:=advance (ctrl:=ctrl) (X:=A) C (env C u weights) loc yRig.cue sz
    have nextRig:Rig prog tab b (pc+1) (n+fee tab w) w N D B (j+1) top ctrl u y name A U (finish K j):=
      ⟨yRig.model,yRig.loaded,cur,yRig.tree,yRig.buf,(yRig.shift (ret:=pc+1) (by omega)).start⟩
    have ok:xs⊆y.desk.shelf.axes:=by
      rw [v.structural.2.2.2.1]
      exact fun _ m=>subset (List.mem_cons_of_mem _ m)
    obtain ⟨Y,T,J,d,go,restCost,zRig,paid,frame₂,fix₂,main,aux⟩:=
      ih (lim.mono (Nat.le_add_right _ _)) (by omega) nextRig (sp.down (by omega)) (ord.rest keep) ok
    rw [List.length_cons,Nat.succ_mul,
      show n+(xs.length*fee tab w+fee tab w)=n+fee tab w+xs.length*fee tab w by omega,
      show j+(xs.length+1)=j+1+xs.length by omega,concat v]
    refine ⟨Y,T,J,_,test.append (cell.append (next.append go)),?_,zRig,?_,
      frame₁.trans frame₂,fix₁.trans fix₂,main.trans keep.main,aux.trans keep.aux⟩
    · unfold limit at restCost ⊢
      rw [Nat.succ_mul]
      unfold each at restCost ⊢
      omega
    exact (issued.plus paid).le (Nat.le_refl _) (by omega)

#print axioms cycleRun
end WordAudit.Sweep
