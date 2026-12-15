import WordAuditPairCellRun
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

theorem traversed (X:Lines b pc (route pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (width:2*grand u≤N) (sz:Small b (g+grand u)) (c:Lit S.env u x k name g):
    ∃Y n,passage C I σ prog pc 0 6 S Y n ∧ n≤11+735*grand u ∧ Frame S.main Y.main ∧ Y.aux=S.aux ∧
      Lit Y.env u x k name g ∧
      Draft S.main Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k (grand u))):=by
  have step (d:Nat) (le:d≤grand u):
      ∃Y n,passage C I σ prog pc 0 1 S Y n ∧ n≤1+735*d ∧ Frame S.main Y.main ∧ Y.aux=S.aux ∧
      Lit Y.env u x k name g ∧ atReg Y.env .ti d ∧
      Draft S.main Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k d)):=by
    induction d with
    | zero =>
      let B:=setReg S .ti 0
      have on:passage C I σ prog pc 0 1 S B 1:=
        Shuttle.pass (op:=.lit .ti 0) X ⟨by simp [route],rfl⟩ (.lit _ fits_zero)
      refine ⟨B,1,on,by decide,.refl _,rfl,⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩,c.ap,c.tp,c.key,c.gl⟩,
        one_bound small_zero,⟨retag (first (s:=x.pre.line) (name:=name) v.empty) ?_,?_,?_,fun _ _ _=>rfl⟩⟩
      · intro i;simp [touch,flats]
      · intro i _ seen;simp [touch,flats] at seen
      intro i _ seen;simp [touch,flats] at seen
    | succ d ih =>
      obtain ⟨Z,n,before,price,f,z,c',tr,old⟩:=ih (by omega)
      have w':Anchor.Witness sc u x k Z.aux name:=z.symm ▸ w
      rw [←z] at old
      obtain ⟨Y,p,now,fee,fy,zy,c'',tr',last⟩:=cell_run (σ:=σ) (C:=C) (I:=I) X a v r w'
        width sz f c' tr le old
      rw [z] at last
      exact ⟨Y,_,before.andThen now,by omega,fy,zy.trans z,c'',tr',last⟩
  obtain ⟨Y,n,prior,cost,f,y,c',tr,final⟩:=step (grand u) (Nat.le_refl _)
  have exit:passage C I σ prog pc 1 6 Y Y 10:=
    jump (e:=gap .terms .ti) X ⟨by decide,rfl⟩ (Freeze.test c'.toConst c'.funds tr) (by omega)
  exact ⟨Y,_,prior.andThen exit,by omega,f,y,c',final⟩

#print axioms traversed
end WordAudit.Pairs.Build
