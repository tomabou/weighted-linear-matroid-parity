import PortChartRackSleep
import PortChartRackRelay

/-! Restart theorem. The exposed-port dictionaries remain a local obligation (and may need a preliminary gauge change); the literal raw augmented board is not presumed to have them. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

variable {routes : Nat→List Nat} {origin : Lex P}
variable (v : Vault sc u g w) (even : u.m%2=0)
include v

variable (seed : Residual sc u g w origin) (reg : Dormant sc u g w routes)

include seed in
theorem roots : Roots sc u (stage u g w origin routes) := by
  intro e m one
  have src : single g.B e=true := one
  obtain ⟨_,absent,_,code⟩ := seed e m src
  refine ⟨absent,?_⟩
  intro i on
  have fst := rootsFree v seed m src
  have none : headKey w i=none := by
    rcases on with rfl|rfl
    · exact fst
    exact (realGate v m).symm.trans fst
  change ParityPriceRead.Enc sc (H w i-origin)
    (ParityRoute.code (ForestPlain.piece g.B i) (List.range (grand u)))
  rw [barePrice none]
  exact code i on

variable [Std.IsLinearOrder P] [OrderedAdd P]

include even seed reg in
theorem station : Station sc u (stage u g w origin routes) w := by
  refine ⟨⟨⟨awake v even seed,oriented v,v.grounded,?_,sleeping v even reg⟩,
    quiet v even reg⟩,escrow v even,shield v even reg,ports v even,plain v even seed⟩
  intro _ _ _ bad
  contradiction

include even seed reg in
theorem restart :
    let r := stage u g w origin routes
    Station sc u r w ∧ Free u r.desk r.mark ∧ Roots sc u r ∧
      (0<defect g.B (graph u) → Closed r.desk.s.g g.M →
      ∃ δ,r.desk.timed (w.cap r.desk r.mark) sc=some δ) := by
  have st := station v even seed reg
  have fr := free v even seed (routes:=routes)
  exact ⟨st,fr,roots v seed,fun d q=>st.hasTime fr even d q⟩

omit v in
theorem installed [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
    {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}
    (boot : PortWeighted.Started T program D y₀)
    (ports : let h:=readHarvest T D.u D.sc y₀
             Dormant D.sc D.u (rack h.board) (reserve h.board) routes) :
    let h := readHarvest T D.u D.sc y₀
    let r := stage D.u (rack h.board) (reserve h.board) h.front.desk.s.origin routes
    Station D.sc D.u r (reserve h.board) ∧ Free D.u r.desk r.mark ∧ Roots D.sc D.u r ∧
      defect r.desk.shelf.B (graph D.u)+4=D.u.m := by
  have result := restart (readSound boot).vault D.even (residualStart boot) ports
  exact ⟨result.1,result.2.1,result.2.2.1,(secondExposure boot).2.1⟩

#print axioms roots
#print axioms station
#print axioms restart
#print axioms installed
end Reopen
end Exit
end PortChart

