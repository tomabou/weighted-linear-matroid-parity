import WordFieldPullIssue
namespace WordRAM.FieldCPU.Pull
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
variable {T : TensorBlocks.Table}


def destAt (T : TensorBlocks.Table) (p : Nat) := p+size (load T)+1
def before (T : TensorBlocks.Table) (front : List Code) :=
   front++place (load T) front.length (destAt T front.length)
def program (T : TensorBlocks.Table) (front back : List Code) :=
   link front (load T) (destAt T front.length) (suffixAt (destAt T front.length)++back)

theorem beforeLen (T : TensorBlocks.Table) (front : List Code) :
    (before T front).length=destAt T front.length := by
  simp [before,destAt,place,StencilCode.length,Nat.add_assoc]

theorem programEq (T : TensorBlocks.Table) (front back : List Code) :
    program T front back=
      before T front++suffixAt (before T front).length++back := by
  rw [beforeLen]
  simp only [program,before,link,List.append_assoc]

def total (u : Input F P) := 2+Seal.fee u.n+1+suffixCost u

theorem opened (C : Codec F f) (weights : Ix b→Word b) (legal : u.Legal)
    (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t (directory T u.n) (physical u.n) X s.line name)
    (bound : ∀i∈s.line.desk.shelf.axes,name i<physical u.n)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X)
    (read : Banked H (Pulse.delta sc u s) d (count u))
    (empty : x.result=[])
    (pre : Start (program T front back) u (pack x X front.length) n)
    (space : Small b (n+total u)) :
    ∃ o j, Native.Run C (env C u weights) (program T front back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤total u := by
  obtain ⟨Y,g,v,input⟩:=start legal dim archive
  obtain ⟨j,sm,p,r⟩:=FieldCPU.run sc C H weights front
    (suffixAt (destAt T front.length)++back) (destAt T front.length) g pre
    (space.down (by unfold total;omega))
  have pos : front.length+size (load T)≤n+j:=p.moves.1
  have eq:=programEq T front back
  have st : Start (before T front++suffixAt (before T front).length++back)
      u (pack x Y (before T front).length) (n+j+1) := by
    rw [←eq,beforeLen]
    exact ⟨⟨Nat.succ_le_succ pos,fun i=>Nat.le_succ_of_le (p.moves.2 i)⟩,
      Nat.le_succ_of_le p.prog,Nat.le_succ_of_le p.rows,Nat.le_succ_of_le p.pairs,
      Nat.le_succ_of_le p.columns⟩
  obtain ⟨out,i,run,res,low⟩:=issue C weights legal a c (Seal.directoryOn table v)
    bound input read empty st (space.down (by unfold total;omega))
  rw [←eq,beforeLen] at run
  exact ⟨out,_,r.append run,res,by unfold total;omega⟩

theorem total_le (legal : u.Legal) : total u ≤ 5915*(u.n*u.n) := by
  have l:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : count u≤u.n := by have:=legal.2.1;unfold count Input.n at *;omega
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n l
  have:= Seal.fee_le legal
  unfold total suffixCost fee price
  unfold Seal.total at this
  omega

#print axioms opened
#print axioms total_le
end WordRAM.FieldCPU.Pull
