import WordAfterCutBoardWide
import WordGiftBind
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordAudit.Foreign.Weave
open Lean.Grind ParityCode ForestLine.Executable
open WordRAM Native Ordinary FieldCPU Low32
open _root_.WordRAM.Native.Probe (Lines index)
open _root_.WordRAM.FieldCPU.Arena (liftTape preserve pinned)
open RollCode (pack Tape)
open StencilRelink (Buffer)
open StencilPort (header)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n D N top tip p w pc j i:Nat} {C:Codec F f} {I:InputROM b f} {u:Input F P} {sc:Scalars P}
  {y:Frontline F P} {name:Nat→Nat} {H J:File b} {T:TensorBlocks.Table} {X Y:Tape F}
  {S:FiveStore.Store F} {ctrl:Ctrl F P} {prog:List Code} {σ τ:State b f} {rev:Bool} {s t:Slots}
open _root_.WordRAM.FieldCPU.Repair.Reseat (At)
open WordAudit.Sweep.Seed.Band (launch work warm)
open WordBootGate (save captureAt ownEnv)
variable {k a d r z K:Nat} {G:Ctrl F P} {plot:Plot} {hot:Bool}

def twice:List Code:=[.capture .terms (.reg 19)]
def batch (T:TensorBlocks.Table):=StencilCode.size (launch T)+1
def length (T:TensorBlocks.Table):=28+batch T+33
def loadAt (T:TensorBlocks.Table) (pc:Nat):=pc+28+batch T
def program (T:TensorBlocks.Table) (pc:Nat):List Code:=
  emit patch pc++(FieldCPU.place (launch T) (pc+28) (loadAt T pc)++
    (twice++(cycle (loadAt T pc+1)++prime)))

theorem placeLen (T:TensorBlocks.Table) (pc:Nat):
    (FieldCPU.place (launch T) (pc+28) (loadAt T pc)).length=batch T:=by
  simp [FieldCPU.place,StencilCode.length,batch]
theorem programLen (T:TensorBlocks.Table) (pc:Nat):(program T pc).length=length T:=by
  simp only [program,List.length_append,show prime.length=1 from rfl,show twice.length=1 from rfl,
    emitted,placeLen,cycleLen,length]
  omega

theorem positions (loc:At pc (program T pc) prog) (cap:Small b (pc+length T)):
    Lines b pc (emit patch pc) prog ∧ FieldCPU.Site prog (launch T) (pc+28) (loadAt T pc) ∧
    Lines b (loadAt T pc) twice prog ∧ Lines b (loadAt T pc+1) (cycle (loadAt T pc+1)) prog ∧
    Lines b (loadAt T pc+1+31) prime prog:=by
  unfold program at loc
  unfold length at cap
  obtain ⟨e,m⟩:=loc.split (emitted _)
  obtain ⟨g,j⟩:=m.split (placeLen ..)
  obtain ⟨a,h⟩:=j.split (show twice.length=1 from rfl)
  obtain ⟨c,d⟩:=h.split (cycleLen _)
  refine ⟨e.lines (emitted _) (cap.down (by omega)),?_,
    a.lines (show twice.length=1 from rfl) (cap.down (by omega)),
    c.lines (cycleLen _) (cap.down (by omega)),
    d.lines (show prime.length=1 from rfl) (cap.down (by omega))⟩
  obtain ⟨f,t,eq,v⟩:=g
  refine ⟨f,t,?_,eq⟩
  rw [v,FieldCPU.link,List.append_assoc,←eq]

theorem double (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:Lines b pc twice prog) (start:Start prog u (pack G X pc) n)
    (lo:19≤n) (sp:Small b n) (endAt:pc+1≤n) (cfg:Const H.env) (dim:X.ix 19=N):
    Run C I prog (state C H (pack G X pc))
      (.step (state C (save H .terms N) (pack G X (pc+1)))) 3 ∧
      Start prog u (pack G X (pc+1)) n ∧ Const (save H .terms N).env ∧
      atReg (save H .terms N).env .terms N:=by
  let σ:=Ordinary.lower b C (pack G X pc)
  have len:index σ 19=N:=(WordAudit.Sweep.liftIndex (sp.down (by omega)) (sp.down (start.moves.2 19))).trans dim
  have e:=captureAt (σ:=σ) (H:=H) (C:=C) (I:=I) (dst:=.terms) (a:=.reg 19) (pc:=pc)
    (sp.down (by omega)) (site.line 0 (by change 0<1;decide))
  rw [show labelAt σ (.reg 19)=N from len] at e
  have sz:Small b N:=len ▸ (σ.ix (idx b 19)).isLt
  refine ⟨?_,⟨⟨endAt,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩,
    ⟨cfg.one,cfg.neg,cfg.space⟩,ownEnv H .terms (nat_fits sz)⟩
  exact .one e


theorem past (e:Edited s t D N top a d r z hot) (q:Scheme s D N top a d r z hot y name)
    (i:Nat) (m:i∈y.desk.shelf.axes):t (address D N (name i))=s (address D N (name i)):=by
  have lo:=q.lo
  have lt:=(q.size i m).2
  refine e.frame _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try unfold address;omega
  intro on
  unfold key address
  omega

#print axioms positions
#print axioms double
#print axioms past
end WordRAM.Native.Pane.AfterCut.Roll
