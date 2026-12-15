import WordFieldCapPick
import WordClockFrame
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 320000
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
def launch (T:TensorBlocks.Table) (front back:List Code) (alt:Nat) :=
  block T front (choose (after T front.length+83) alt++back)

theorem tailSite (front back op q:List Code) (cmd:StencilCode.Cmd) (d:Nat)
    (off:front.length+StencilCode.size cmd+1=d)
    (cap:Small b (d+op.length+q.length)) :
    Lines b (d+op.length) q (FieldCPU.link front cmd d (op++(q++back))) := by
  let pre:=front++FieldCPU.place cmd front.length d
  have size:pre.length=d:=by
    unfold pre FieldCPU.place
    rw [List.length_append,List.length_append,List.length_map,StencilCode.length,←Nat.add_assoc]
    exact off
  have line : Lines b (d+op.length) q ((pre++op)++(q++back)) := by
    have eq:(pre++op).length=d+op.length:=by rw [List.length_append,size]
    refine ⟨cap,?_⟩
    intro i m
    rw [List.getD,List.getD,List.getElem?_append_right (by omega),eq,Nat.add_sub_cancel_left,
      List.getElem?_append_left m]
  rw [List.append_assoc pre] at line
  exact line

theorem atCount (front back:List Code) (cmd:StencilCode.Cmd) (d alt:Nat)
    (off:front.length+StencilCode.size cmd+1=d)
    (cap:Small b (d+106)) :
    Lines b (d+83) (choose (d+83) alt)
      (FieldCPU.link front cmd d (place d++(choose (d+83) alt++back))) := by
  have room:Small b (d+(place d).length+(choose (d+83) alt).length):=by
    rw [show (place d).length=83 by rfl,show (choose (d+83) alt).length=23 by rfl]
    exact cap
  have l:=tailSite front back (place d) (choose (d+83) alt) cmd d off room
  rw [show (place d).length=83 by rfl] at l
  exact l

theorem assigned (T:TensorBlocks.Table) (front back:List Code) (alt:Nat)
    (cap:Small b (after T front.length+106)) :
    Lines b (after T front.length+83) (choose (after T front.length+83) alt)
      (launch T front back alt) := by
  exact atCount front back (project (header T)) (after T front.length) alt rfl cap

def tariff (N r w₀:Nat) (x:Sheet F P) := allowance N x + cost N r w₀ x

structure Exact (H Y:File b) (σ τ:Ordinary.State b f₀) (N B:Nat) : Prop where
  shared:∃(g:Mem b) (U:File b),Chrono.Frame H.main g 8 18 ∧ Same g U.main 5 4 1 ∧
    U.aux=H.aux ∧ Scratch.Clean U Y
  keep:∀i,Small b i→(i<3 ∨ 7<i)→i≠14→i≠23→i≠24→(i<B ∨ B+3*N≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem screened (l:Lines b pc (choose pc alt) prog) : Lines b pc (choose pc alt) (Scratch.fence prog) :=
  Scratch.within l rfl

theorem run (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (launch T front back alt) J.u (pack orig X front.length) n)
    (big:4≤J.u.m) (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:high J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+106)) (empty:Small b alt)
    (s:Supply file.main J.N x A D₀)
    (a:ReadyClock sc J.u x) (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃Y τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (launch T front back alt)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤tariff J.N r w₀ x ∧ outcome sc J.u x (after T front.length+83) alt τ dec m V M ∧
      Board (header T) J.N X Y ∧ Exact file U
        (lower b C (pack orig Y (after T front.length))) τ J.N (startAt (header T) J.N) ∧
      index τ 19=J.N ∧ Engine sc J.u U dec K m r w₀ V M := by
  let suffix:=choose (after T front.length+83) alt++back
  obtain ⟨Y,y,Z,H,q,e,l,p,fr,mark,tape,screen,length,_,view,mirror⟩:=
    native C file weights front suffix pre big hdr dim endAt budget (wide.down (by omega)) s a.1 act fit
  have eng:=kept engine mark tape screen
  have loc:=screened (assigned T front back alt wide)
  obtain ⟨τ,U,t,walk,bill,result,f,last⟩:=pick (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩)
    loc p empty a eng length view mirror
  obtain ⟨ev,safe⟩:=Scratch.replay walk
  exact ⟨_,_,_,_,e.append ev,Nat.add_le_add l bill,result,fr,
    ⟨⟨y,H,mark,tape,screen.aux,safe⟩,
      fun j sj r a b c t=>(f.keep _ sj r a).trans (screen.keep _ sj (by omega) b c t),
      f.data.trans screen.data,f.out.trans screen.out⟩,
    (f.keep 19 (wide.down (by omega)) (by decide) (by decide)).trans length,last⟩

#print axioms run
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
