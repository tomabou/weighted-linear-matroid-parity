import WordAuditPairCell
namespace WordAudit.Pairs.Build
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

def route (pc:Nat):List Code:=
  [.lit .ti 0,.branch (gap .terms .ti) .zero (pc+6),
   .compute true .seen signal,.execute false flatCmd,
   .compute false .ti (advance .ti),.branch .zero .zero (pc+1)]

theorem jump {off dst n:Nat} (X:Lines b pc (route pc) prog)
    (layout:off<6 ∧ (route pc).getD off (.ordinary .abort)=.branch e .zero (pc+dst))
    (read:Eval S.main S.env e v n) (le:v≤0):passage C I σ prog pc off dst S S (n+1+4):=by
  have s:Small b (pc+6):=X.cap
  have sm:Small b (pc+off):=s.down (by have:=layout.1;omega)
  have pos:(go σ (pc+off)).pc.val=pc+off:=idx_eq sm
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+off)) (H:=S) (target:=pc+dst) read Eval.zero
  unfold WordRAM.Native.chosen at ev
  rw [ite_eq_left (by omega)] at ev
  refine .one ?_
  unfold WordRAM.Native.Tick WordRAM.Native.fetch
  rw [pos,X.line off layout.1,layout.2]
  exact ev

theorem cell_run (X:Lines b pc (route pc) prog) (a:Aim h x.pre.line name N)
    (v:Pack h N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (width:2*grand u≤N) (sz:Small b (g+grand u))
    (fj:Frame h S.main) (c:Lit S.env u x k name g)
    (tr:atReg S.env .ti d) (lo:d<grand u)
    (old:Draft M S.main N x.pre.line name Q g (touch Q (flats S.aux name x k d))):
    ∃Y n,passage C I σ prog pc 1 1 S Y n ∧ n≤735 ∧ Frame h Y.main ∧ Y.aux=S.aux ∧
      Lit Y.env u x k name g ∧ atReg Y.env .ti (d+1:Nat) ∧
      Draft M Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k (d+1))):=by
  have skip:passage C I σ prog pc 1 2 S S 10:=by
    have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+1)) (H:=S) (target:=pc+6)
      (Freeze.test c.toConst c.funds tr) Eval.zero
    unfold WordRAM.Native.chosen at ev
    rw [ite_eq_right (by omega)] at ev
    exact Shuttle.pass (op:=.branch (gap .terms .ti) .zero (pc+6)) X ⟨by simp [route],rfl⟩ ev
  let B:=setReg S .seen (amount S.aux name x k d)
  have md:=measured r w c tr lo
  have read:passage C I σ prog pc 2 3 S B 13:=
    Shuttle.pass (op:=.compute true .seen signal) X ⟨by simp [route],rfl⟩ (.compute md md.fits)
  have c':Base B.env u g:=⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩
  have st:atReg B.env .ti d:=tr
  have got:atReg B.env .seen (amount S.aux name x k d):=by
    simp [B,setReg,atReg,WordRAM.bind,WordRAM.decode md.fits]
  obtain ⟨m,q,fired,f,done,fee⟩:=flat_cell c' a v r w fj st got width lo sz old
  let D:File b:={B with main:=m}
  let Y:=setReg D .ti (d+1:Nat)
  have run:passage C I σ prog pc 3 4 B D (q+1):=
    Shuttle.pass (op:=.execute false flatCmd) X ⟨by simp [route],rfl⟩ (.execute fired)
  have sm:=c.funds.small.down lo
  have bump:passage C I σ prog pc 4 5 D Y 5:=
    Shuttle.pass (op:=.compute false .ti (advance .ti)) X ⟨by simp [route],rfl⟩
      (.compute (Freeze.bump c'.toConst st sm) (nat_fits sm))
  have tail:passage C I σ prog pc 5 1 Y Y 6:=jump (e:=.zero) X ⟨by decide,rfl⟩ .zero (by decide)
  exact ⟨Y,_,(((skip.andThen read).andThen run).andThen bump).andThen tail,by omega,fj.trans f,
    rfl,⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩,c.ap,c.tp,c.key,c.gl⟩,one_bound sm,done⟩

#print axioms cell_run
end WordAudit.Pairs.Build
