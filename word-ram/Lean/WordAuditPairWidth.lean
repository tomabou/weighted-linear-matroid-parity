import WordGaugeEntryRun
import WordGaugeNarrow
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


variable {s : Log F P} {B : RebuildLive.State F (Lex P)} {mk : k∈B.w.keys}
  {δ : Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)

local notation "Z" => (Log.shade (s.openArm B k mk δ q₀ pool r p xs) cells)

theorem spaceOf (run : Thread s B k g₀ r mk sc δ q₀ pool e p xs)
    (ok : Break s B k r g₀ mk sc δ) (lay : Inside q₀ Gph B k g₀)
    (physical : Trail.Narrow h q₀ s.offset)
    (room : ∀i,s.desk.s.g.role i=.plus→Small b (s.desk.s.g.block i+1)):
    ∀i,(Z).desk.s.g.role i=.plus → Small b ((Z).desk.s.g.block i+1):=by
  intro i mi
  let v:=s.spread B k mk δ q₀ p xs.length
  let u:=s.openArm B k mk δ q₀ pool r p xs
  have exact₀:u.desk.s.g.role i=.plus:=Desk.dimPlus.mp mi
  change Small b (u.desk.s.g.block i+1)
  have same:u.desk.s.g.block i=v.desk.s.g.block i:=congrFun
    (Thread.table (s:=s) (b:=B) (m:=mk) (xs:=xs) (q:=q₀)
      (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.1 i
  rw [same]
  by_cases outside:∀k∈BoardWalk.keys q₀.key xs,v.desk.s.g.block i≠s.offset+k
  · have fixed:Log.Fixed v u i:=Log.fixed ((ok.named lay).ofRoute lay.layout run.route) outside
    have active:=fixed.role.symm.trans exact₀
    rw [Log.splitRole] at active
    rw [Log.splitKey]
    split at active
    · contradiction
    next ne=>rw [ite_eq_right ne];exact room _ active
  obtain ⟨l,hit,eq⟩:∃l∈BoardWalk.keys q₀.key xs,v.desk.s.g.block i=s.offset+l:=
    Classical.byContradiction fun no=>outside fun k mem eq=>no ⟨k,mem,eq⟩
  obtain ⟨⟨x,y⟩,m,rfl⟩:=List.mem_map.mp hit
  obtain ⟨ax,nx,_⟩:=lay.layout.pairFacts (run.route.member m).1
  have read:=physical.active x ax nx
  have fits:Fits b (get h .gram 8 0 x):=Subtype.property _
  rw [read] at fits
  rw [eq]
  exact fits

#print axioms spaceOf
end Entry
end Tint
end WordRAM.Native.Low32.Chrono
