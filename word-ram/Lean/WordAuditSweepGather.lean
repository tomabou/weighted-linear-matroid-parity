import WordAuditSweepHot
import WordAuditSweepExtract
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
open WordAudit.Pairs.Build (at8)
variable {q:Cue}
structure Cursor (H:File b) (N j:Nat):Prop extends Const H.env where
  dim:atReg H.env .terms N
  pos:atReg H.env .ti j

theorem Cursor.mono (a:Cursor H N j) (fr:Kept H J):Cursor J N j:=by
  refine ⟨fr.const a.toConst,?_,?_⟩
  · unfold atReg;rw [fr.regs _ (by decide) (by decide) (by decide)];exact a.dim
  unfold atReg;rw [fr.regs _ (by decide) (by decide) (by decide)];exact a.pos

def axis:=at8 30 (.reg .ti)
def donor:=at8 13 (entry axis)
def stem:=at8 13 (prev axis)
def target:=at8 13 axis
def gather (pc:Nat):List Native.Code:=
  extract donor 22 pc++extract stem 23 (pc+19)++extract target 24 (pc+38)

def get2 (X:Tape F) (r i:Nat):=setI (setI X 24 i) r i
def header (X:Tape F) (q:Cue):=get2 (get2 (get2 X 22 q.donor) 23 q.stem) 24 q.target

theorem Table.get2 (a:Table b B N X) (l:r≤24):Table b B N (Sweep.get2 X r i):=
  (a.put (Nat.le_refl _)).put l

def preparation (N:Nat):=load donor+load stem+load target+9+3*costAt N

theorem loadThree (loc:Site prog b pc (gather pc)) (tree:Table b B N X)
    (a:Cursor H N j) (hot:∀J,Kept H J→Hot J.main J.env axis N q):
    ∃J k,Run C I prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl (header X q) (pc+57)))) k ∧
      k≤preparation N ∧ Kept H J:=by
  have s:=hot H ⟨rfl,rfl,fun _ _ _ _=>rfl⟩
  obtain ⟨U,k₁,p₁,l₁,f₁⟩:=ingest (C:=C) (I:=I) (ctrl:=ctrl)
    (pc:=pc) (r:=22) (e:=donor) loc.left.left tree a.toConst a.dim s.donor
    s.valid.1 (by decide)
  have t:=hot _ f₁
  have c:=a.mono f₁
  obtain ⟨V,k₂,p₂,l₂,f₂⟩:=ingest (C:=C) (I:=I) (ctrl:=ctrl)
    (pc:=pc+19) (r:=23) (e:=stem) loc.left.right
    (tree.get2 (i:=q.donor) (show 22≤24 by decide)) c.toConst c.dim t.stem
    t.valid.2.1 (by decide)
  have z:=hot _ (f₁.trans f₂)
  have d:=c.mono f₂
  obtain ⟨W,k₃,p₃,l₃,f₃⟩:=ingest (C:=C) (I:=I) (ctrl:=ctrl)
    (pc:=pc+38) (r:=24) (e:=target) loc.right
    ((tree.get2 (i:=q.donor) (show 22≤24 by decide)).get2 (i:=q.stem) (show 23≤24 by decide))
    d.toConst d.dim z.target z.valid.2.2 (by decide)
  exact ⟨_,_,p₁.append (p₂.append p₃),by unfold preparation;omega,f₁.trans (f₂.trans f₃)⟩

theorem labels (X:Tape F) (q:Cue):StencilShearScalar.Labels (header X q) q.donor q.stem q.target:=
  ⟨rfl,rfl,rfl⟩

theorem hold (X:Tape F) (q:Cue):StencilQuiet.Hold X (header X q):=by
  refine ⟨?_,fun _ _ _=>rfl⟩
  intro j h
  unfold StencilQuiet.Fixed at h
  simp [header,get2,setI,ParityMachine.put,show j≠22 by omega,show j≠23 by omega,show j≠24 by omega]

#print axioms loadThree
end WordAudit.Sweep
