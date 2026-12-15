import WordAuditSweepAscend
import WordAuditSweepDrain
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

local notation "o" => (Expr.reg Reg.old)
variable {A:File b}

structure Base (A H:File b) (N r:Nat) (s:Frontline F P) (xs:List Nat):Prop where
  regs:EnvAt H N r xs.length
  aux:H.aux=A.aux
  record:Done A.main H.main N xs
  pre:Prefix s xs

def rate:=upRate+downRate

theorem discover (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (info:Installed A.main N s name) (a:Station sc u s w)
    (p:Base A H N r s xs) (m:r∈s.desk.shelf.axes) (u:r∉xs):
    ∃J,∃ys:List Nat,passage C I prog ctrl X (pc+7) H (pc+21) J
      (6+(ys.length-xs.length)*rate) ∧ Base A J N r s ys ∧ xs⊆ys ∧ r∈ys:=by
  have bnd:=siteRoom loc
  let U:=save H .old r
  let Y:=save U .dig 0
  have a₀:=p.regs
  have p₁:passage C I prog ctrl X (pc+7) H (pc+8) U 3:=
    setSigned (dst:=.old) (e:=.reg .ti) (bnd.down (by omega)) (loc.line 7 (show 7<24 by decide))
      (.reg a₀.pos)
  have p₂:passage C I prog ctrl X (pc+8) U (pc+9) Y 3:=
    setSigned (dst:=.dig) (bnd.down (by omega)) (loc.line 8 (show 8<24 by decide)) .zero
  have st:Stored A Y N r xs []:=⟨⟨⟨⟨⟨a₀.one,a₀.neg,a₀.space⟩,a₀.dim,a₀.pos⟩,a₀.len⟩,
    one_bound small_zero⟩,p.aux,p.record,trivial⟩
  have pen:Pending s r xs [r]:=⟨.root m,List.disjoint_cons_left.mpr ⟨u,by simp⟩⟩
  have start:atReg U.env .old r:=one_bound a₀.pos.small
  obtain ⟨Z,t,path,upPass,cur,pending,done,_⟩:=ascend (X:=X) (ctrl:=ctrl)
    C I loc info a p.pre st pen start
  obtain ⟨J,ys,popPass,z,pre,sub,root,eq⟩:=drain (X:=X) (ctrl:=ctrl)
    C I loc info a p.pre cur pending done
  refine ⟨J,ys,((p₁.trans p₂).trans (upPass.trans popPass)).le ?_,⟨z.regs.toEnvAt,z.aux,z.record,pre⟩,
    sub,root⟩
  rw [eq,Nat.add_sub_cancel_left,rate,Nat.mul_add,List.length_nil,Nat.sub_zero]

#print axioms discover
end WordAudit.Sweep.Forest
