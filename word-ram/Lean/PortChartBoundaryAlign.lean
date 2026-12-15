import PortChartBoundaryReflect
import BoardPageCopyArm
/-! Reducible singularity of the through-cut rows follows from the
*old* unique price tag, not injectivity on the installed panel. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (mk : k∈h.board.new) (ext : h.board.zones k (copies h.board side k)=false)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "X₀" => shadow h.board side k
local notation "Y₀" => shadow h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

theorem Origin.old (r : Origin b side i x o) (ann : Annotated b G) :
    x ∈ b.beforeRows++b.beforeCols := by
  have f:=r.base ann
  cases side
  · exact List.mem_append_right _ f
  exact List.mem_append_left _ f

theorem reflectSep (b : Proposal F (Lex P)) (i j : Nat) :
    b.amount i j=b.amount j i := ParityTight.sep_symm _ _ _ _ _

include a pkt mk ext
theorem mirror :
    (B).zones k (Y₀)=false ∧ (B).amount (D) (Y₀)=v (D)+v (Y₀) := by
  have c : Origin (B) (!side) (T) (Y₀) (some k):=.copy mk
  have off:=(opposite a.annotation mk (headMark a mk ext)).2
  have fee:=basePay a pkt c
  rw [←pkt.initial _ (c.old a.annotation)] at fee
  have sum:=budDist a mk ext (headMark a mk ext) off
  have ⟨plus,dep⟩:=armPrice a pkt mk ext
  exact ⟨off,by grind only⟩

include busy p
theorem align
    (r : Origin (B) side i x o) (c : Origin (B) (!side) j y d)
    (on : (B).zones k i=true) (off : (B).zones k j=false)
    (hit : panel (B) side i j≠0) (fee : (B).amount i j=v i+v j)
    (level : v i-depth₀ i = v (D)-depth₀ (D)) :
    ∀ z∈bank (B) (!side),(B).zones k z=false →
      panel (B) side i z=panel (B) side (X₀) z := by
  have kc:=(ports a.annotation mk).mem
  have wire:=baseWire a pkt kc r c on off hit fee
  have xx:=distance a.annotation kc r c on off hit
  have ox := (oldMask a r k).symm.trans xx.1
  have oy := (oldMask a c k).symm.trans xx.2.1
  have flag : allows (B) i o j=true := by
    rw [picture a.annotation r c] at hit
    split at hit
    · next ok => exact ok.1
    contradiction
  have ⟨mono,allowed⟩:=r.shadowCut a.annotation kc on off flag
  have eq:=a.oldContactOnly busy p mk (shadowSite a mk ext) ox oy wire
    ((baseHeight a pkt r mono).symm.trans (level.trans (budHeight a pkt mk ext)))
  intro z mz oz
  obtain ⟨u₀,o₀,c₀⟩:=originAt mz
  exact (clone a.annotation kc r on allowed c₀ oz).trans
    (congrArg (fun l=>panel (B) side l z) eq)

#print axioms Origin.old
#print axioms reflectSep
#print axioms mirror
#print axioms align
end PortChart.Exit.Boundary
