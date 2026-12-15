import WordAuditSweepLayout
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

theorem dispatch {c:Bool} (l:Layout b tab pc stop prog) (h:Reads H.main H.env sideAt (Ingest.bit c)):
    ∃k,Run C I prog (state C H (pack ctrl X (pc+60)))
      (.step (state C H (pack ctrl X (call tab pc c)))) k ∧ k≤load sideAt+11:=by
  have site:Site prog b (pc+60) (tail tab pc):=l.unit.right
  have test:Node prog (pc+60) (.branch sideAt .zero (call tab pc false)):=
    site.line 0 (show 0<4 by decide)
  have room:=l.fit
  cases c
  · obtain ⟨j,p,w⟩:=splitAt (C:=C) (I:=I) (ctrl:=ctrl) (X:=X)
      (room.down (by omega)) test h (ite_eq_left (show Ingest.bit false≤0 by decide))
    exact ⟨_,p,by omega⟩
  obtain ⟨j,p,w⟩:=splitAt (C:=C) (I:=I) (ctrl:=ctrl) (X:=X)
    (room.down (by omega)) test h (ite_eq_right (show ¬ Ingest.bit true≤0 by decide))
  have go:Node prog (pc+61) (.branch .zero .zero (call tab pc true)):=
    site.line 1 (show 1<4 by decide)
  obtain ⟨k,r,d⟩:=hop (C:=C) (I:=I) (ctrl:=ctrl) (X:=X) (H:=H) (room.down (by omega)) go
  exact ⟨_,p.append r,by omega⟩

theorem startGather (a:Start prog u (pack ctrl X pc) n) (hi:N≤n) (fit:ret≤n)
    (ok:q.Legal N):Start prog u (pack ctrl (header X q) ret) n:=by
  refine ⟨⟨fit,?_⟩,a.prog,a.rows,a.pairs,a.columns⟩
  intro i
  have old:X.ix i≤n:=a.moves.2 i
  obtain ⟨d,r,t⟩:=ok
  change (header X q).ix i≤n
  simp only [header,get2,setI,ParityMachine.put]
  split_ifs <;>omega

theorem fixed (X:Tape F) (q:Cue) (lo:27≤D):FixedTape D X (header X q):=by
  constructor
  intro j h
  simp [header,get2,setI,ParityMachine.put,show j≠22 by omega,show j≠23 by omega,show j≠24 by omega]

def span (tab:TensorBlocks.Table) (pc:Nat):=call tab pc false
def hotCost (tab:TensorBlocks.Table) (w N:Nat):=preparation N+load sideAt+12+fee tab w

theorem booked (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (start:Start prog u (pack ctrl X (pc+2)) n)
    (sp:Small b (n+fee tab w)) (place:span tab pc≤n) (hi:N≤n) (buf:Buffer tab S N w D X)
    (width:N≤64*w*w) (tree:Table b B N X) (a:Cursor H N j)
    (hot:∀J,Kept H J→Hot J.main J.env axis N q)
    (paid:WordField.Counted w S T [q.code F] 0 2):
    ∃Y J k,Run C (env C u weights) prog (state C H (pack ctrl X (pc+3)))
      (.step (state C J (pack ctrl Y (pc+62)))) k ∧ k≤hotCost tab w N ∧
      Start prog u (pack ctrl Y (pc+62)) (n+fee tab w) ∧
      Buffer tab T N w D Y ∧ Frame tab N D X Y ∧ FixedTape D X Y ∧ Kept H J:=by
  obtain ⟨U,k₁,p,l,e⟩:= loadThree (C:=C) (I:=env C u weights) (ctrl:=ctrl) loc.gatherAt tree a hot
  obtain ⟨k₂,v,m⟩:=dispatch (C:=C) (I:=env C u weights) (ctrl:=ctrl) (X:=header X q)
    loc (hot _ e).col
  have pos:call tab pc q.column≤n:=by
    simp only [span,call,Bool.false_eq_true,ite_false] at place
    unfold call
    split <;>omega
  have low:pc+62≤n:=by
    simp only [span,call,Bool.false_eq_true,ite_false] at place;omega
  obtain ⟨u',fr⟩:=StencilShearOne.low buf (hold X q)
  have qv:=(hot _ e).valid
  obtain ⟨Y,h,go,w,ready,buf',fr',safe⟩:=fire sc C weights U (loc.invoke q.column)
    (startGather start hi pos qv) sp low u' width (labels X q) qv paid
  exact ⟨Y,U,_,p.append (v.append go),by unfold hotCost;omega,ready,buf',fr.trans fr',
    (fixed X q (StencilShearOne.big buf)).trans safe,e⟩

#print axioms booked
end WordAudit.Sweep
