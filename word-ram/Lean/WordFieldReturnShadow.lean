import WordFieldReturnEmpty
import WordFieldReturnStartup
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 280000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size


namespace Inactive


open WordRAM.Native.Bias.Account
open WordRAM.Native.Bias.Pay.Cycle (Fixed labelAtRow)
open WordRAM.Native.Bias.Pay (Current)
open Salary.Roster.Journal (Placed)
open WordRAM.Native.Reentry (Chart)
open WordBootGate (save ownEnv)
open WordBootAuxCPU (atPC)
variable {D:File b} {K R₀ w₀:Nat}

theorem chart (a:Chart x h r) (sf:Keep h out x.book.cs.length) (sm:Small b 66) :
    Chart x out r:=by
  have e:=sf.gr 1 (sm.down (by decide)) (by decide)
  have op {n i j:Nat} {z:Int} (a : Op h n i j z) : Op out n i j z :=
    ⟨a.base,(e _ _).trans a.left,(e _ _).trans a.right,(e _ _).trans a.op,a.pm⟩
  have e₃:=sf.gr 3 (sm.down (by decide)) (by decide)
  have e₄:=sf.gr 4 (sm.down (by decide)) (by decide)
  refine ⟨⟨⟨fun _ m=>op (a.ext.links _ m),fun _ m=>op (a.ext.roll _ m),fun _ m=>op (a.ext.leaf _ m)⟩,
    fun _ m=>(e _ _).trans (a.ext.rev _ m),fun _ m=>op (a.ext.dbl _ m),?_⟩,
    ⟨a.idx.dim,fun _ m=>(sf.early _ m _).trans (a.idx.lhs _ m),fun _ m=>(sf.early _ m _).trans (a.idx.rhs _ m),
    fun _ m=>(sf.early _ m _).trans (a.idx.tipAt _ m),fun _ m=>(e₃ _ _).trans (a.idx.ptr _ m),
    fun _ m _ n=>(e₄ _ _).trans (a.idx.mask _ m _ n)⟩⟩
  intro i hi;rw [e];exact op (a.ext.aim _ hi)

theorem output (o:Output h N c) (sf:Keep h out (after c).book.cs.length) (sm:Small b 66):
    Output out N c:=by
  have g:=sf.gr 8 (sm.down (by decide)) (by decide)
  have g₂ (k:Nat) (m:k∈(after c).book.cs):=sf.early k (by rw [cs];exact (cuts c).mp m)
  have g₇:=sf.gr 7 (sm.down (by decide)) (by decide)
  have g₅:=sf.gr 5 (sm.down (by decide)) (by decide)
  have g₁₄:=sf.gr 14 (sm.down (by decide)) (by decide)
  have g₁₅:=sf.gr 15 (sm.down (by decide)) (by decide)
  have p:=o.current
  have t:Current out N (after c):=⟨fun i m=>(g _ _).trans (p.active _ m),fun i m=>(g _ _).trans (p.pin _ m),
    fun i m=>(g _ _).trans (p.marks _ m),fun i m=>(g _ _).trans (p.idle _ m)⟩
  have a:Record.Data out N (after c):=
    fun _ m _ l=>(g₁₅ _ _).trans (o.record _ m _ l)
  have flags:Flags out N c:=
    ⟨⟨chart o.chart sf sm,a⟩,t.active,t.pin,fun _ m=>⟨(g _ _).trans (o.rows _ m).inv,
      (g _ _).trans (o.rows _ m).fwd,(g _ _).trans (o.rows _ m).row⟩,
     fun _ m=>(g₂ _ m _).trans (o.mask.first _ m),fun _ m=>(g₂ _ m _).trans (o.mask.last _ m),
     fun _ m _ l=>(g₇ _ _).trans (o.mask.bits _ m _ l)⟩
  have pl:Placed out (after c):=
    ⟨fun _ m=>(g₁₄ _ _).trans (o.seeded.left _ m),fun _ m=>(g₁₄ _ _).trans (o.seeded.right _ m),
     fun _ m=>(g₁₄ _ _).trans (o.seeded.keys _ m),(g₅ _ _).trans o.seeded.count⟩
  obtain ⟨f,d,e⟩:=o.model
  exact ⟨⟨flags,pl,t.marks⟩,⟨f,fun i mi=>⟨(g _ _).trans (d i mi).1,
    (g _ _).trans (d i mi).2.1,(g _ _).trans (d i mi).2.2⟩,e⟩,t⟩

#print axioms output

end Inactive
end Tint.Return
end WordRAM.Native.Low32.Chrono
