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
theorem narrow (run : Thread s B k g₀ r mk sc δ q₀ pool e p xs)
    (ok : Break s B k r g₀ mk sc δ) (lay : Inside q₀ Gph B k g₀)
    (seq : Along q₀ Gph pool g₀ e p xs)
    (a : Trail.Args file.env N e r p) (physical : Trail.Narrow file.main q₀ s.offset)
    (table : Relay.Table file.main)
    (old : Wired file.main s.desk.s)
    (prev : Used N s.desk.s (bud B.w k) p (parent file.main))
    (bound : bud B.w k<N) (len : q₀.units.length≤N)
    (room : ∀i,(Z).desk.s.g.role i=.plus → Small b ((Z).desk.s.g.block i+1))
    (code : Native.fetch prog σ=.execute false path) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) (742*N+91) ∧
      Delta file.main out ∧ Relay.Live out N (Z).desk.s ∧ Wired out (Z).desk.s := by
  have c:=chain seq.1 run.unique
  have m:=physical.load lay.layout (ok.named (width:=xs.length) (p:=p) lay) seq.1
  obtain ⟨y,op,fr,tb,stable,ng⟩:=execute a c m table (Nat.le_trans run.bound len)
  have post := unfoldArm (mk:=mk) (l:=s) (δ:=δ) (q:=q₀) (pool:=pool) (r:=r) (xs:=xs) bound prev
  have exact₀:=dim (pool:=cells) post
  have stored := spread (mk:=mk) (l:=s) (δ:=δ) (q₀:=q₀) (pool:=pool) (r:=r) (xs:=xs) (p:=p) old
  refine ⟨y,.one ?_,fr,⟨tb,fun i mi=>(stable _ (room i mi)).trans (exact₀ i mi),room⟩,
    fun i mi=>(ng _ (room i mi)).trans (stored i (Desk.dimPlus.mp mi))⟩
  unfold Tick;rw [code];exact .execute op

#print axioms narrow
end Entry

end Tint
end WordRAM.Native.Low32.Chrono
