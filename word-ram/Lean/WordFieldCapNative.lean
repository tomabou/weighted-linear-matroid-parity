import WordFieldCapSupply
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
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
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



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

def after (T:TensorBlocks.Table) (pc:Nat) := pc+StencilCode.size (project (header T))+1

def block (T:TensorBlocks.Table) (front back:List Code) :=
  let d:=after T front.length
  link front (project (header T)) d (place d++back)

theorem installed (T:TensorBlocks.Table) (front back:List Code)
    (wide:Small b (after T front.length+83)) :
    Lines b (after T front.length) (place (after T front.length)) (block T front back) := by
  let d:=after T front.length
  let pre:=front++FieldCPU.place (project (header T)) front.length d
  have size:pre.length=d:=by
    simp only [pre,FieldCPU.place,List.length_append,List.length_map,StencilCode.length,
      List.length_cons,List.length_nil,d,after,Nat.add_assoc]
  refine ⟨wide,?_⟩
  intro i m
  change (pre++(place d++back)).getD (d+i) _=_
  rw [List.getD,List.getD,List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left,
    List.getElem?_append_left m]

def allowance (N:Nat) (x:Sheet F P) := 3285*N+520+ticket N x

theorem native (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (block T front back) J.u (pack orig X front.length) n)
    (big:4≤J.u.m) (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:high J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+83))
    (s:Supply file.main J.N x A D₀)
    (a:Ready sc J.u x) (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N) :
    ∃Y y τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (block T front back)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤allowance J.N x ∧ τ.pc.val=after T front.length+83 ∧
      Board (header T) J.N X Y ∧ Chrono.Frame file.main y 8 18 ∧ Same y U.main 5 4 1 ∧
      Screen (startAt (header T) J.N) (3*J.N)
        (lower b C (pack orig Y (after T front.length))) τ (before file J.N U.main) U ∧
      index τ 19=J.N ∧ Flat.Trie.Wide.Cabin (rootAt (header T) J.N) (startAt (header T) J.N) J.N τ U ∧
      View sc J.u x τ dec m V M (name x (startAt (header T) J.N)) ∧ Mirrored τ J.N x := by
  let d:=after T front.length
  obtain ⟨Y,t,le,layout,run,base⟩:=FieldCPU.Trie.launch sc C file weights
    front (place d++back) d pre big hdr dim endAt budget
  have addr:(lower b C (pack orig Y d)).pc.val=d:=idx_eq (show Small b d from wide.down (by unfold d;omega))
  have bound:=FieldCPU.Trie.room big hdr
  obtain ⟨y,τ,U,q,e,l,p,extra⟩:=generate (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩) (installed T front back wide)
    addr base s a act (by omega)
  exact ⟨_,_,_,_,_,run.append e,by unfold allowance;omega,p,layout,extra⟩

#print axioms native
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
