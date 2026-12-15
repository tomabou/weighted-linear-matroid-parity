import WordAuditPairLaw
import WordAuditPairSense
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

def pick (v g i:Nat):Nat×Nat:=if v=0 then (i,g) else (g,i)

theorem release (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (front back:List Native.Code)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N) (δ:ParityPrice.Lex P)
    (buf:Buffer t S N W D (tape x)) (room:N≤64*W*W)
    (ld:x.index 22=name d₀) (lr:x.index 23=name r₀)
    (li:x.index 24=name p₀) (lj:x.index 25=name g₀)
    (pre:Start (code (sense t) front ret back) u (jump x front.length) n)
    (retOk:ret≤n) (space:Small b (n+price t W)):
    ∃ (y:Ctrl F P) (l:Nat),
      Native.Run C ⟨image b C u,weights⟩ (code (sense t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) l ∧
      l≤price t W+1 ∧ Preserve (tape x) (tape y) ∧ Buffer t S N W D (tape y) ∧
      (y.index 21≤1) ∧
      (∀i,pick (y.index 21) g₀ i=BoardCalendar.orient (a.shiftBoard δ) k p₀ g₀ i mk) ∧
      Start (code (sense t) front ret back) u (jump y ret) (n+price t W):=by
  obtain ⟨args,fwd,rev⟩:=physical a mk pay cab m high δ
  obtain ⟨y,l,p,fee,frame,next,v,st⟩:=native sc C H weights front back buf room ld lr args.row
    args.col args.nz li lj args.incoming args.entry pre retOk space
  refine ⟨y,l,p,fee,frame,next,?_,?_,st⟩
  · rw [v];split <;> decide
  intro i
  rw [v]
  unfold BoardCalendar.orient
  dsimp only
  rw [fwd,rev]
  split <;> rfl

#print axioms release
end WordAudit.Schur
