import WordAuditPairFinish
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} {M:Nat→Nat}


/-- The 24 export opcodes, field selector, jump, then 11-opcode parent and gate receiver. -/
def resumeAt (t:Table) (pc:Nat):Nat:=pc+24+(sense t).size+1
def onBoard (t:Table) (front back:List Native.Code):List Native.Code:=
  chart t front (resumeAt t front.length) (finish 1++back)


theorem finishLines (t:Table) (front back:List Native.Code) (sm:Small b ((resumeAt t front.length)+11)):
    Lines b (resumeAt t front.length) (finish 1) (onBoard t front back):=by
  let A:=front++send front.length
  let pre:=(A++ChartNative.body (sense t) A.length)++[Native.Code.ordinary (.jump (resumeAt t front.length))]
  have len:pre.length=(resumeAt t front.length):=by
    simp [pre,A,ChartNative.body,resumeAt,show ∀i,(send i).length=24 from fun _=>rfl,(sense t).length,Nat.add_assoc]
  refine ⟨sm,?_⟩
  intro i hi
  have eq:onBoard t front back=pre++finish 1++back:=by
    simp [onBoard,chart,ChartNative.code,pre,A,List.append_assoc]
  rw [eq,←len]
  exact WordBootCell.embedded _ _ _ i hi


#print axioms finishLines
end WordAudit.Schur
