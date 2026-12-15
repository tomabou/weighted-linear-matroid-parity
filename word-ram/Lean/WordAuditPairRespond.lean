import WordAuditPairCursor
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

def code (pc:Nat):List Code:=
  [.ordinary (.le (.reg 29) (.reg 28) (pc+7)),
   .capture .ti (.ptr 28),.ordinary (.inc (.reg 28) (.reg 28)),
   .capture .tj (.ptr 28),.ordinary (.inc (.reg 28) (.reg 28)),
   .execute false mutualPair,.ordinary (.jump pc)]

theorem one (L:Lines b pc (code pc) prog) (c:Const S.env) (r:Aim S.main s name N)
    (queue:Queue σ ((name i,name j)::ps))
    (mi:i∈s.desk.shelf.axes) (mj:j∈s.desk.shelf.axes) (pair:q₀.mate i=j) (rev:q₀.mate j=i):
    ∃Y,Run C I prog (atPC σ S pc) (.step (atPC (turn σ) Y pc)) 265 ∧
        Safe σ (turn σ) ∧ Queue (turn σ) ps ∧
        Const Y.env ∧ Y.aux=S.aux ∧ Residue S.main Y.main s q₀ ∧
        get Y.main .gram 8 10 i=q₀.mate i ∧ get Y.main .gram 8 10 j=q₀.mate j:=by
  obtain ⟨rest,kept,l,t,lt⟩:=advance c.space queue
  have sm:Small b (pc+7):=L.cap
  have low (i:Nat) (le:i≤7) :Small b (pc+i):=sm.down (by omega)
  have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=S) (dest:=pc+7) (a:=29) (c:=28)
    (low 0 (by decide)) (L.line 0 (by decide:0<7))
  rw [ite_eq_right (show ¬labelAt σ (.reg 29)≤labelAt σ (.reg 28) from Nat.not_le_of_lt lt)] at test
  let B:=save S .ti (name i)
  let D:=save B .tj (name j)
  have cap:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=S) (dst:=.ti) (a:=.ptr 28)
    (low 1 (by decide)) (L.line 1 (by decide:1<7))
  rw [l] at cap
  have adv:=addAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=28)
    (low 2 (by decide)) (L.line 2 (by decide:2<7))
  have cap' :=captureAt (C:=C) (I:=I) (σ:=bump σ 28) (H:=B) (dst:=.tj) (a:=.ptr 28)
    (low 3 (by decide)) (L.line 3 (by decide:3<7))
  rw [t] at cap'
  have adv':=addAt (C:=C) (I:=I) (σ:=bump σ 28) (H:=D) (r:=28)
    (low 4 (by decide)) (L.line 4 (by decide:4<7))
  have c':Const D.env:=⟨c.one,c.neg,c.space⟩
  have li:atReg D.env .ti (name i):=by
    have a:atReg B.env .ti (name i):=one_bound (r.low.down (Nat.le_of_lt (r.dest _ mi)))
    exact a
  have lj:atReg D.env .tj (name j):=one_bound (r.low.down (Nat.le_of_lt (r.dest _ mj)))
  obtain ⟨h,ex,f,s,u⟩:=execute c' r mi mj pair rev li lj
  let Y:File b:={D with main:=h}
  have run:passage C I (turn σ) prog pc 5 6 D Y 255:=
    Shuttle.pass (op:=.execute false mutualPair) L ⟨by simp [code],rfl⟩ (.execute ex)
  have back:=jumpAt (C:=C) (I:=I) (σ:=turn σ) (H:=Y) (dest:=pc)
    (low 6 (by decide)) (L.line 6 (by decide:6<7))
  exact ⟨Y,.more test (.more cap (.more adv (.more cap' (.more adv' (run.append (.one back)))))),
    kept,rest,c',rfl,f,s,u⟩

#print axioms one
end WordAudit.Pairs.Reply
