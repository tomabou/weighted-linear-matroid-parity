import WordAfterCutBoard
import WordGiftBind
namespace WordRAM.Native.Pane.AfterCut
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
open WordAudit.Sweep.Seed (launch work warm)
open WordBootGate (save captureAt ownEnv)
variable {k a d r z:Nat} {G:Ctrl F P} {plot:Plot} {hot:Bool}
def ixTape (X:RollCode.Tape F) (t:Slots):RollCode.Tape F:={X with ix:=t}

theorem drawTape (C:Codec F f) (I:InputROM b f) (H:File b)
    (run:Paint plot X.ix t k) (site:Lines b pc (emit plot pc) prog)
    (start:Start prog u (pack G X pc) n)
    (ports:Small b (peak plot)) (room:Small b (n+k)) (endAt:pc+width plot≤n+k):
    ∃j,Run C I prog (state C H (pack G X pc))
        (.step (state C H (pack G (ixTape X t) (pc+width plot)))) j ∧ j≤k ∧
        Start prog u (pack G (ixTape X t) (pc+width plot)) (n+k):=by
  obtain ⟨j,h,le⟩:=run
  have m:Capped X.ix n:=start.moves.2
  have st:=h.compile (C:=C) (I:=I) (H:=H) (σ:=Ordinary.lower b C (pack G X pc)) site ports m
    (room.down (by omega))
  exact ⟨_,st,le,⟨endAt,fun i=>Nat.le_trans (h.boundary m i) (by omega)⟩,
    Nat.le_trans start.prog (by omega),Nat.le_trans start.rows (by omega),Nat.le_trans start.pairs (by omega),
    Nat.le_trans start.columns (by omega)⟩


def prime:List Code:=[.capture .terms (.reg 1)]
def batch (T:TensorBlocks.Table):=StencilCode.size (launch T)+1
def length (T:TensorBlocks.Table):=29+batch T+28
def loadAt (T:TensorBlocks.Table) (pc:Nat):=pc+29+batch T
def program (T:TensorBlocks.Table) (pc:Nat):List Code:=
  prime++(emit patch (pc+1)++(FieldCPU.place (launch T) (pc+29) (loadAt T pc)++cycle (loadAt T pc)))

theorem patchWide:width patch=28:=by decide
theorem patchPeak:peak patch≤26:=by decide
theorem emitted (pc:Nat):(emit patch pc).length=28:=(WordAudit.Foreign.Weave.span ..).trans patchWide
theorem placeLen (T:TensorBlocks.Table) (pc:Nat):
    (FieldCPU.place (launch T) (pc+29) (loadAt T pc)).length=batch T:=by
  simp [FieldCPU.place,StencilCode.length,batch]
theorem programLen (T:TensorBlocks.Table) (pc:Nat):(program T pc).length=length T:=by
  simp only [program,List.length_append,show prime.length=1 from rfl,emitted,placeLen,cycleLen,length]
  omega

theorem positions (loc:At pc (program T pc) prog) (cap:Small b (pc+length T)):
    Lines b pc prime prog ∧ Lines b (pc+1) (emit patch (pc+1)) prog ∧
    FieldCPU.Site prog (launch T) (pc+29) (loadAt T pc) ∧
    Lines b (loadAt T pc) (cycle (loadAt T pc)) prog:=by
  unfold program at loc
  unfold length at cap
  obtain ⟨a,h⟩:=loc.split (show prime.length=1 from rfl)
  obtain ⟨e,m⟩:=h.split (emitted _)
  obtain ⟨g,j⟩:=m.split (placeLen ..)
  refine ⟨a.lines rfl (cap.down (show pc+prime.length≤_ by change pc+1≤_;omega)),
    e.lines (emitted _) (cap.down (by omega)),?_,
    j.lines (cycleLen _) (cap.down (by omega))⟩
  obtain ⟨f,t,eq,v⟩:=g
  refine ⟨f,t,?_,eq⟩
  rw [v,FieldCPU.link,List.append_assoc,←eq]

theorem first (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:Lines b pc prime prog) (start:Start prog u (pack G X pc) n)
    (sp:Small b n) (endAt:pc+1≤n) (cfg:Const H.env) (dim:X.ix 1=N):
    Run C I prog (state C H (pack G X pc))
      (.step (state C (save H .terms N) (pack G X (pc+1)))) 3 ∧
      Start prog u (pack G X (pc+1)) n ∧ Const (save H .terms N).env ∧
      atReg (save H .terms N).env .terms N:=by
  let σ:=Ordinary.lower b C (pack G X pc)
  have len:index σ 1=N:=(WordAudit.Sweep.liftIndex (sp.down (by omega)) (sp.down (start.moves.2 1))).trans dim
  have e:=captureAt (σ:=σ) (H:=H) (C:=C) (I:=I) (dst:=.terms) (a:=.reg 1) (pc:=pc)
    (sp.down (by omega)) (site.line 0 (by change 0<1;decide))
  rw [show labelAt σ (.reg 1)=N from len] at e
  have sz:Small b N:=len ▸ (σ.ix (idx b 1)).isLt
  refine ⟨?_,⟨⟨endAt,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩,
    ⟨cfg.one,cfg.neg,cfg.space⟩,ownEnv H .terms (nat_fits sz)⟩
  exact .one e

#print axioms positions
#print axioms first
end WordRAM.Native.Pane.AfterCut
