import WordAuditPairRespond
namespace WordAudit.Pairs.Reply
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

def Legal (ps:StencilPivotQueue.Pairs) (name:Nat→Nat) (s:Frontline F P) (q:Tiles):Prop:=
  ∀p∈ps,∃i∈s.desk.shelf.axes,∃j∈s.desk.shelf.axes,p=(name i,name j) ∧ q.mate i=j ∧ q.mate j=i

def Done (ps:StencilPivotQueue.Pairs) (name:Nat→Nat) (s:Frontline F P) (q:Tiles) (h:Mem b):Prop:=
  ∀p∈ps,∀i∈s.desk.shelf.axes,name i=p.1 ∨ name i=p.2→get h .gram 8 10 i=q.mate i

theorem scan (L:Lines b pc (code pc) prog) (c:Const S.env) (r:Aim S.main s name N)
    (queue:Queue σ ps) (ok:Legal ps name s q₀):
    ∃τ Y,Run C I prog (atPC σ S pc) (.step (atPC τ Y (pc+7))) (265*ps.length+1) ∧
        Safe σ τ ∧ index τ 28=index σ 29 ∧
        Const Y.env ∧ Y.aux=S.aux ∧ Residue S.main Y.main s q₀ ∧ Done ps name s q₀ Y.main:=by
  induction ps generalizing σ S with
  | nil =>
    have sm:Small b (pc+7):=L.cap
    have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=S) (dest:=pc+7) (a:=29) (c:=28)
      (sm.down (show pc+0≤pc+7 from by omega)) (L.line 0 (by decide:0<7))
    have eq:index σ 29=index σ 28:=by simpa using queue.stop
    rw [ite_eq_left (show labelAt σ (.reg 29)≤labelAt σ (.reg 28) from Nat.le_of_eq eq)] at test
    exact ⟨σ,S,.one test,⟨fun _ _ _=>rfl,rfl,rfl⟩,eq.symm,c,rfl,.refl _ _ _,fun _ m=>by contradiction⟩
  | cons p tail ih =>
    obtain ⟨i,mi,j,mj,rfl,pair,rev⟩:=ok p (.head _)
    obtain ⟨Y,run,safe,next,cy,aux,frame,e,f⟩:=one (C:=C) (I:=I) L c r queue mi mj pair rev
    obtain ⟨τ,Z,rest,kept,lo,cz,slots,frm,last⟩:=ih cy (frame.aim r) next (fun _ m=>ok _ (.tail _ m))
    rw [List.length_cons,show 265*(tail.length+1)+1=265+(265*tail.length+1) by omega]
    refine ⟨τ,Z,run.append rest,safe.trans kept,lo.trans (safe.1 _ (c.space.down (by decide)) (by decide)),
      cz,slots.trans aux,frame.trans frm,?_⟩
    intro p mp l ml matched
    rcases List.mem_cons.mp mp with rfl|inTail
    · have unique (i:Nat) (mi:i∈s.desk.shelf.axes) (eq:name l=name i):l=i:=by
        have eq':=(r.decode _ ml).inv
        rw [eq,(r.decode _ mi).inv] at eq';omega
      rcases matched with hit|hit
      · rw [unique i mi hit]
        exact frm.retain mi e
      rw [unique j mj hit]
      exact frm.retain mj f
    exact last p inTail l ml matched

#print axioms scan
end WordAudit.Pairs.Reply
