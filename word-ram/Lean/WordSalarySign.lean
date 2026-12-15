import WordSalaryReceive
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

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

open WordRAM.FieldCPU.Pulse (even odd)
namespace Residual

/-- The sign of a *selected* even axis is forced by the signed pulse.
If no such axis is selected, its basis bit never contributes. -/
def score (v : Int) : Int:=if even v then if 0<v then -4 else 4 else 0

theorem rangeScore (v : Int) : -4≤score v ∧ score v≤4 := by
  unfold score;split <;>repeat' first|split|decide

theorem direction {B L : List Nat}
    (p : 2*j∈L ↔ even (-WordRAM.FieldCPU.Pulse.digit B L j)=true) :
    score (-WordRAM.FieldCPU.Pulse.digit B L j) =
      if even (-WordRAM.FieldCPU.Pulse.digit B L j) then 2*ForestLine.coeff B j else 0 := by
  by_cases a : 2*j∈B <;> by_cases b : 2*j+1∈B <;>
    by_cases x : 2*j∈L <;> by_cases y : 2*j+1∈L <;>
    simp [score,WordRAM.FieldCPU.Pulse.digit,WordRAM.FieldCPU.Pulse.unit,ParityGrowth.sign,ForestLine.coeff,a,b,x,y,even] at p ⊢

theorem price (ready : Ready sc u x) (c : Contact x) (lt : j<grand u) :
    score (WordRAM.FieldCPU.Pulse.delta sc u x j)=amount x.harvest u j := by
  obtain ⟨e,_⟩:=WordRAM.FieldCPU.Pulse.both ready c lt
  have z:=direction e
  rw [amount,(trits ready c lt).1]
  simp only [and_iff_right lt]
  exact z

def post : Cmd:=.store .gram (lit 6) pos (lit 2) (table score cell (-2) 5)
def project : Cmd:=.loop .dig (.reg .ti) post

theorem sweep (ok : Const ρ) (size : Small b (2*grand u))
    (start : atReg ρ .outer d) (count : atReg ρ .ti (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (infile : ∀j<grand u,get old .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j)
    (n : Nat) (small : n≤grand u) :
    ∃g fee, Steps old ρ .dig post n g fee ∧ Same old g 6 2 1 ∧
      (∀j<n,get g .gram 6 (2*j+1) 2=amount x.harvest u j) ∧ fee≤1+425*n := by
  induction n with
  | zero=>exact ⟨_,_,.start,.id,fun _ l=>by omega,by omega⟩
  | succ j ih=>
    obtain ⟨g,fee,prev,eq,done,le⟩:=ih (by omega)
    have sz:=WordRAM.FieldCPU.Pulse.small (B:=x.line.desk.shelf.B) (xs:=reals sc u x.harvest) j
    have bj : -2≤WordRAM.FieldCPU.Pulse.delta sc u x j ∧ WordRAM.FieldCPU.Pulse.delta sc u x j≤2:=by unfold WordRAM.FieldCPU.Pulse.delta;omega
    let env:=bind ρ .dig j
    have sj : atReg env .dig j:=one_bound (count.small.down (by omega))
    have label : atReg env .labels (1:Nat):=ok.one
    have a : Const env:=⟨ok.one,ok.neg,ok.space⟩
    have hd : Eval g env axis (2*j : Nat) 3:=by
      rw [Nat.two_mul,Int.natCast_add]
      exact .add (var_read sj) (var_read sj)
        (by rw [←Int.natCast_add];exact nat_fits (size.down (by omega)))
    have tl : Eval g env pos (2*j+1 : Nat) 5:=by
      rw [Int.natCast_add]
      exact .add hd (var_read label)
        (by rw [←Int.natCast_add];exact nat_fits (size.down (by omega)))
    have rd : Eval g env cell (WordRAM.FieldCPU.Pulse.delta sc u x j) 4:=by
      rw [←infile j small,←eq.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
      exact .load zero_read (var_read (show atReg env .outer d from start)) (var_read sj)
    obtain ⟨t,read,bill⟩:=a.lookup (n:=5) rd score (by intro z;have:=rangeScore z;omega) (-2) (by omega)
    have fit : Fits b (score (WordRAM.FieldCPU.Pulse.delta sc u x j)):=ok.fits (by have:=rangeScore (WordRAM.FieldCPU.Pulse.delta sc u x j);omega)
    rw [price ready c small] at read fit
    refine ⟨_,_,.step prev (count.small.down (by omega))
      (.store (a.literal 6 (by decide)) tl (a.literal 2 (by decide)) read),
      eq.add (i:=0) (by decide) _,?_,by omega⟩
    intro i mi
    have si:=size.down (show 2*i+1≤2*grand u by omega)
    rw [read_put _ _ _ (a.space.down (by decide)) si (a.space.down (by decide)) _ _ _ fit]
    by_cases cur : i=j
    · rw [cur,ite_eq_left (by simp)]
    rw [ite_eq_right (by omega)]
    exact done _ (by omega)

#print axioms price
#print axioms sweep
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32

