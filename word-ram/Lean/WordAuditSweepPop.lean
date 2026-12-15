import WordAuditSweepClimb
import WordAuditSweepLedger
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

def dropped (H:File b) (xs path:List Nat) (i:Nat):=
  save (modify (save (save H .dig path.length) .old i) (flush H.main xs i)) .tj (xs.length+1:Nat)
def downRate:=load (at8 33 (.reg .dig))+220

theorem pop (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc (code pc))
    (p:Stored A H N r xs (i::path)) (near:i<N) (space:xs.length<N):
    passage C I prog ctrl X (pc+14) H (pc+19) (dropped H xs path i) (downRate-12) ∧
      Stored A (dropped H xs path i) N r (xs++[i]) path:=by
  have bnd:=siteRoom loc
  have a:=p.regs
  let K:=save H .dig path.length
  let V:=save K .old i
  let W:=modify V (insert H.main 30 xs.length i)
  let Z:=modify V (flush H.main xs i)
  have t:Small b path.length:=a.top.small.down (by rw [List.length_cons];omega)
  have hi:=a.dim.small.down (Nat.le_of_lt near)
  have u:=a.dim.small.down (show xs.length+1≤N from space)
  have e:((i::path).length:Int)+ -1=path.length:=by rw [List.length_cons];omega
  have rd:=(Reads.reg (h:=H.main) a.top).added (Reads.reg a.neg) (by rw [e];exact nat_fits t)
  rw [e] at rd
  have p₁:passage C I prog ctrl X (pc+14) H (pc+15) K 5:=
    setSigned (dst:=.dig) (e:=dec) (bnd.down (by omega)) (loc.line 14 (show 14<24 by decide)) rd
  have c:Const K.env:=⟨a.one,a.neg,a.space⟩
  have top:atReg K.env .dig path.length:=one_bound t
  have di:atReg V.env .old i:=one_bound hi
  have data:=p.stack
  rw [Stack] at data
  have rv:Reads K.main K.env (at8 33 (.reg .dig)) i:=
    field c 33 (by decide) (.reg top) data.1
  have p₂:passage C I prog ctrl X (pc+15) K (pc+16) V (load (at8 33 (.reg .dig))+2):=
    setSigned (dst:=.old) (bnd.down (by omega)) (loc.line 15 (show 15<24 by decide)) rv
  have cc:Const V.env:=⟨a.one,a.neg,a.space⟩
  have len:atReg V.env .tj xs.length:=a.len
  have p₃:passage C I prog ctrl X (pc+16) V (pc+17) W 88:=
    putCell (d:=30) (x:=o) (e:=.reg .tj) (bnd.down (by omega)) (loc.line 16 (show 16<24 by decide))
      cc (by decide) (.reg len) (.reg di)
  have p₄:passage C I prog ctrl X (pc+17) W (pc+18) Z 88:=
    putCell (d:=32) (x:=.reg .labels) (e:=o) (k:=1) (bnd.down (by omega))
      (loc.line 17 (show 17<24 by decide)) cc (by decide) (.reg di) (.reg cc.one)
  have inc₁:Reads Z.main Z.env (inc .tj) (xs.length+1:Nat):=
    (Reads.reg len).added (.reg cc.one) (nat_fits u)
  have p₅:passage C I prog ctrl X (pc+18) Z (pc+19) (dropped H xs path i) 5:=
    setSigned (dst:=.tj) (bnd.down (by omega)) (loc.line 18 (show 18<24 by decide)) inc₁
  obtain ⟨mem,rest⟩:=append p.record data.2 a.space a.dim.small hi a.len.small
  refine ⟨(p₁.trans (p₂.trans (p₃.trans (p₄.trans p₅)))).le (by unfold downRate;omega),
    ⟨⟨⟨⟨⟨a.one,a.neg,a.space⟩,a.dim,a.pos⟩,?_⟩,top⟩,p.aux,mem,rest⟩⟩
  rw [List.length_append]
  exact one_bound u

#print axioms pop
end WordAudit.Sweep.Forest
