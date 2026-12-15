import WordFieldPulseSum
import WordCPUOrigin
import WordSalarySupply
namespace WordRAM.FieldCPU.Pulse
open Lean.Grind ParityCode PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open ParityBud (ends)
open ForestLine.Executable
open PortController (grand)
set_option linter.unusedSimpArgs false
open ParityPriceRead (Enc)
open PortEpoch.Physical (keys armKeys)
open PortEpoch.Physical.Sparse (raw raw_iff selectedReal reals)
open PortChart.Exit.Reopen.Gauge (Docket)
open ParityShieldPort (depth)
open Reopen (H)
set_option maxRecDepth 6600
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {v : Harvest.Present sc u s w} {routes storage : Nat→List Nat}
  {i j b r k : Nat} {xs ys B : List Nat} {x : Sheet F P}

open WordOrbit WordRelative Native
open Consult.Roster (Common Slots)
open Native.Low32.Salary.Gather (Row desc)
open WordFredman (Cell)
variable {T : TensorBlocks.Table} {file : File b} {V : Store} {M ot : Nat→Int}
   {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
   {m R w K : Nat} {role : ParityGuard.Role}

def delta (sc : Scalars P) (u : Input F P) (x : Sheet F P) (j : Nat) :=
  -digit x.line.desk.shelf.B (reals sc u x.harvest) j

theorem exactTag (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x) :
    Tagged sc (List.range (grand u)) x.line.desk.s.origin (delta sc u x) := by
  have p := negative (signed a c)
  unfold impulse at p
  rw [show -(-(x.line.desk.s.origin+x.line.desk.s.origin)) =
        x.line.desk.s.origin+x.line.desk.s.origin by grind only] at p
  exact p

theorem read (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x)
    (p : Common en Q role (desc w (grand u)) R w m M V ot owner) (lt : j<grand u) :
    ot j=delta sc u x j := by
  refine Stitch.uniqueAux p.origin (exactTag a c) ?_ (List.mem_range.mpr lt)
  intro l
  have := p.align l
  have := Signed.center x.line.desk.shelf.B l
  have := small (B:=x.line.desk.shelf.B) (xs:=reals sc u x.harvest) l
  unfold delta
  omega

theorem row (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x)
    (table : TripleTable file V M m R w K)
    (p : Common en Q role (desc w (grand u)) R w m M V ot owner)
    (cap : grand u≤R*w) :
    Row file.aux Q.origin R w (grand u) (delta sc u x) := by
  refine ⟨cap,?_,?_⟩
  · intro l _
    have := small (B:=x.line.desk.shelf.B) (xs:=reals sc u x.harvest) l
    unfold delta
    omega
  intro i hi j hj hj'
  rw [table.aux.digits _ hi _ p.base.live _ hj,p.base.dig]
  simp only [desc,ite_eq_left hj',Option.map_some,Option.getD_some]
  exact read a c p (by omega)

#print axioms row
end WordRAM.FieldCPU.Pulse
