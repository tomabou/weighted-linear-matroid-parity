import WordFieldCapPark
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)




variable {Y:File b}
theorem gram (v:Scratch.Clean Y U) (i j k:Nat) :
    get U.main .gram i j k=get Y.main .gram i j k :=
  congrArg Subtype.val (v.bank false .gram _ _ _ (by simp [Scratch.Reserved]))

theorem unchanged (eq:Same h Y.main 5 4 1) (v:Scratch.Clean Y U)
    (d:Nat) (sz:Small b d) (ne:d≠5) (j k:Nat) :
    get U.main .gram d j k=get h .gram d j k := by
  have t:=eq.gr d sz j _ (show Small b (WordRAM.idx b k).val from (WordRAM.idx b k).isLt) (.inl ne)
  have e : WordRAM.idx b (WordRAM.idx b k).val=WordRAM.idx b k:=Fin.ext (idx_eq (WordRAM.idx b k).isLt)
  unfold get at t;rw [e] at t
  exact (gram v _ _ _).trans t

theorem Exact.pages (q:Exact file U σ τ N base) (d:Nat) (sz:Small b d) (no:d≠5) (j:Nat)
    (sj:Small b j) (nj:d≠8 ∨ j≠18) (k:Nat) :
    get U.main .gram d j k=get file.main .gram d j k := by
  obtain ⟨_,_,f,y,_,v⟩:=q.shared
  exact (unchanged y v _ sz no _ _).trans (f.gr _ sz _ sj nj _)

theorem Exact.supply (q:Exact file U σ τ N base) (s:Supply file.main N x A D₀)
    (a:Ready sc u x) (sq:Small b 66) (room:Small b N) : Supply U.main N x A D₀ := by
  obtain ⟨g,Y,f,w,_,v⟩:=q.shared
  have y:=s.hold a sq room f
  have e (d:Nat) (sz:d≤66) (ne:d≠5) (j k:Nat) :=
    unchanged w v _ (sq.down sz) ne j k
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,s.room,s.bound,s.count,?_,?_⟩
  · exact fun _ m=>(e 14 (by decide) (by decide) _ _).trans (y.journal.left _ m)
  · exact fun _ m=>(e 14 (by decide) (by decide) _ _).trans (y.journal.right _ m)
  · exact fun _ m=>(e 14 (by decide) (by decide) _ _).trans (y.journal.keys _ m)
  · rw [gram v,w.gr 5 (sq.down (by decide)) 0 9 (sq.down (by decide)) (by decide),y.journal.count]
  · obtain ⟨val,r,h⟩:=y.view
    refine ⟨val,?_,h⟩
    intro i m
    exact ⟨(e 8 (by decide) (by decide) _ _).trans (r _ m).1,
      (e 8 (by decide) (by decide) _ _).trans (r _ m).2.1,
      (e 8 (by decide) (by decide) _ _).trans (r _ m).2.2⟩
  · exact fun _ m=>(e 8 (by decide) (by decide) _ _).trans (y.blocks _ m)
  · exact fun _ m=>(e 2 (by decide) (by decide) _ _).trans (y.indices.first _ m)
  · exact fun _ m=>(e 2 (by decide) (by decide) _ _).trans (y.indices.last _ m)
  · exact fun _ m _ i=>(e 7 (by decide) (by decide) _ _).trans (y.indices.bits _ m _ i)
  · exact fun _ m p=>(e 13 (by decide) (by decide) _ _).trans (y.first _ m p)
  exact fun _ m=>(e 13 (by decide) (by decide) _ _).trans (y.last _ m)

#print axioms Exact.supply
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
