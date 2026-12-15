import WordAuditSweepBooked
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

structure Rig (prog:List Native.Code) (tab:TensorBlocks.Table) (b pc n w N D B j top:Nat)
    (ctrl:Ctrl F P) (u:Input F P) (s:Frontline F P) (name:Nat→Nat)
    (X:Tape F) (S:FiveStore.Store F) (H:File b):Prop where
  model:WordField.Model s name top S
  loaded:Installed H.main N s name
  cue:Cursor H N j
  tree:Table b B N X
  buf:Buffer tab S N w D X
  start:Start prog u (pack ctrl X pc) n

structure Limits (tab:TensorBlocks.Table) (pc n w N D B top:Nat):Prop where
  high:top≤N
  place:span tab pc≤n
  fits:N≤n
  addr:D≤B
  width:N≤64*w*w

theorem Limits.port (l:Limits tab pc n w N D B top):pc+64≤n:=by
  have a:=l.place
  simp only [span,call,Bool.false_eq_true,ite_false] at a
  omega

theorem Limits.mono (l:Limits tab pc n w N D B top) (m:n≤a):Limits tab pc a w N D B top:=
  ⟨l.high,Nat.le_trans l.place m,Nat.le_trans l.fits m,l.addr,l.width⟩

theorem Rig.shift (p:Rig prog tab b pc n w N D B j top ctrl u s name X S H) (h:ret≤n):
    Rig prog tab b ret n w N D B j top ctrl u s name X S H:=
  ⟨p.model,p.loaded,p.cue,p.tree,p.buf,stepPC (j:=0) p.start h⟩

theorem FrameId (_u:Buffer tab S N w D X): Frame tab N D X X:=
  ⟨Nat.le_refl _,fun _ _ _=>rfl,⟨rfl,rfl⟩,fun _ _ _=>rfl,Nat.le_refl _⟩

def visitCost (tab:TensorBlocks.Table) (w N:Nat):=
  load (select axis)+5+hotCost tab w N

theorem oneVisit (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (lim:Limits tab pc n w N D B top)
    (p:Rig prog tab b (pc+2) n w N D B j top ctrl u s name X S H)
    (sp:Small b (n+fee tab w)) (look:get H.main .gram 8 30 j=i)
    (mi:i∈s.desk.shelf.axes) (v:Visit sc u book s i z):
    ∃Y T J k,Run C (env C u weights) prog (state C H (pack ctrl X (pc+2)))
      (.step (state C J (pack ctrl Y (pc+62)))) k ∧ k≤visitCost tab w N ∧
      Rig prog tab b (pc+62) (n+fee tab w) w N D B j top ctrl u z name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck s [i])) 0 2 ∧
      Frame tab N D X Y ∧ FixedTape D X Y ∧ Kept H J:=by
  have test:Node prog (pc+2) (.branch (select axis) .zero (pc+62)):=
    loc.unit.line 2 (show 2<64 by decide)
  have read:Reads H.main H.env axis i:=field p.cue.toConst 30 (by decide) (.reg p.cue.pos) look
  have chk:=p.loaded.test p.cue.toConst p.cue.dim read mi v.beforeStation
  have room:=loc.fit.down (show pc+2≤pc+64 by omega)
  have cap:=lim.port
  rw [Sweeper.deck]
  cases e:Sweeper.stage s i with
  | none=>
    have ez:=v.missed e
    subst z
    rw [e] at chk
    obtain ⟨k,path,bill⟩:= splitAt (C:=C) (I:=env C u weights) (ctrl:=ctrl)
      (X:=X) room test chk (ite_eq_left (by decide))
    have nx:=stepPC (j:=fee tab w) (ret:=pc+62) p.start (by omega)
    exact ⟨X,S,H,k,path, Nat.le_trans bill (Nat.le_add_right _ _),
      ⟨p.model,p.loaded,p.cue,p.tree,p.buf,nx⟩,(WordField.Counted.nil _ _).le
        (Nat.le_refl _) (Nat.zero_le _),FrameId p.buf,⟨fun _ _=>rfl⟩,⟨rfl,rfl,fun _ _ _ _=>rfl⟩⟩
  | some r=>
    rw [e] at chk
    obtain ⟨k,path,bill⟩:=splitAt (C:=C) (I:=env C u weights) (ctrl:=ctrl)
      (X:=X) room test chk (ite_eq_right (show ¬ (1:Int)≤0 by decide))
    have cards:∀J,Kept H J→Hot J.main J.env axis N (WordField.rename name (Sweeper.card s i r)):=by
      intro J h
      have c:=p.cue.mono h
      rw [h.main]
      have rd:Reads H.main J.env axis i:=field c.toConst 30 (by decide) (.reg c.pos) look
      exact p.loaded.hot c.toConst c.dim rd mi v.beforeStation e
        (fun j m=>Nat.lt_of_lt_of_le (p.model.lt j m) lim.high)
    obtain ⟨T,paid,model⟩:=WordField.issue v p.model e w
    obtain ⟨Y,J,h,go,cost,start,buf,fr,fix,held⟩:=booked sc C weights loc p.start sp lim.place
      lim.fits p.buf lim.width p.tree p.cue cards paid
    have ld:=p.loaded.after v
    rw [←held.main] at ld
    exact ⟨Y,T,J,_,path.append go,by unfold visitCost;omega,
      ⟨model,ld,p.cue.mono held,fix.keep p.tree lim.addr,buf,start⟩,paid,fr,fix,held⟩

#print axioms oneVisit
end WordAudit.Sweep
