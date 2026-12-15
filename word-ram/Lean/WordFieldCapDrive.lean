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




open WordRelative.Signed WordRelative.Source
def image (T:TensorBlocks.Table) (front back:List Code) (alt:Nat) :=
  launch T front (stash++back) alt

theorem atStash (front back:List Code) (cmd:StencilCode.Cmd) (d alt:Nat)
    (off:front.length+StencilCode.size cmd+1=d)
    (cap:Small b (d+109)) :
    Lines b (d+83+23) stash
      (FieldCPU.link front cmd d (place d++(choose (d+83) alt++(stash++back)))) := by
  have room:Small b (d+((place d)++choose (d+83) alt).length+stash.length):=by
    rw [List.length_append,show (place d).length=83 by rfl,
      show (choose (d+83) alt).length=23 by rfl]
    exact cap
  have l:=tailSite front back (place d++choose (d+83) alt) stash cmd d off room
  rw [List.length_append,show (place d).length=83 by rfl,
    show (choose (d+83) alt).length=23 by rfl,List.append_assoc (place d)] at l
  exact l

theorem linked (T:TensorBlocks.Table) (front back:List Code) (alt:Nat)
    (cap:Small b (after T front.length+109)) :
    Lines b (after T front.length+83+23) stash (image T front back alt) :=
  atStash front back (project (header T)) (after T front.length) alt rfl cap

theorem drive (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (image T front back alt) J.u (pack orig X front.length) n)
    (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:high J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+109)) (empty:Small b alt)
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled T sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃Y σ τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (image T front back alt)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤6*grand J.u*WordAudit.Clock.tax J.u r w₀+3 ∧
      parked sc J.u x.pre (after T front.length+83) alt τ dec m V M ∧
      Board (header T) J.N X Y ∧ Exact file U
        (lower b C (pack orig Y (after T front.length))) σ J.N (startAt (header T) J.N) ∧
      Aside σ τ ∧ index τ 19=J.N ∧ Engine sc J.u U dec K m r w₀ V M := by
  obtain ⟨ok,src,ac⟩:=swept en step ticks s act
  obtain ⟨Y,σ,U,q,e,l,res,f,g,h,t⟩:=run C file weights front (stash++back) pre en.big hdr dim
    endAt budget (wide.down (by omega)) empty src ok ac fit engine
  obtain ⟨τ,j,ev,le,out,fr⟩:=park e (linked T front back alt wide) (wide.down (by omega)) res
  have sz:=WordAudit.sizes en.legal
  have bound:=WordSize.tickets a track
  have fee:tariff J.N r w₀ x.pre≤6*grand J.u*WordAudit.Clock.tax J.u r w₀:=
    paid (x:=x.pre) (N:=J.N) sz.1 sz.2.2 bound r w₀
  exact ⟨Y,σ,τ,U,j,ev,le.trans (Nat.add_le_add_right (l.trans fee) _),out,f,g,fr,
    (fr.keep 19 (wide.down (by omega)) (by decide)).trans h,t⟩
#print axioms drive
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
