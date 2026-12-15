import WordFieldPullReady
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

def suffixAt (pc : Nat) := codeAt pc++Terminal.emit (pc+14)
def suffixCost (u : Input F P) := fee u + Terminal.fee u.n

theorem issue (C : Codec F f) (weights : Ix b→Word b) (legal : u.Legal)
    (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t D N X s.line name)
    (bound : ∀i∈s.line.desk.shelf.axes,name i<N)
    (input : Terminal.Loaded u D N X [])
    (read : Banked H (Pulse.delta sc u s) d (count u))
    (empty : x.result=[])
    (st : Start (front++suffixAt front.length++back) u (pack x X front.length) n)
    (cap : Small b (n+suffixCost u)) :
    ∃o j, Native.Run C (env C u weights) (front++suffixAt front.length++back)
        (state C H (pack x X front.length)) (.finish o) j ∧
       reveal o=s.harvest.result sc u ∧ j≤suffixCost u := by
  have p : Site (front++suffixAt front.length++back) front.length:=by
    simpa only [suffixAt,List.append_assoc] using placed front (Terminal.emit (front.length+14)++back)
  have e : Terminal.Site (erase (front++suffixAt front.length++back)) (front.length+14) := by
    have l : (front++codeAt front.length).length=front.length+14 :=by rw [List.length_append];rfl
    have g:=Terminal.coded (front++codeAt front.length) back
    rw [l] at g
    simpa only [suffixAt,Terminal.emit,List.append_assoc] using g
  obtain ⟨y,L,i,li,pos,got,sy,run⟩:=gather (C:=C) (weights:=weights) p sc st rfl read
    input.zero input.limit input.endLabel (by
      change 12≤X.ix 5;rw [input.pane];have:=table.lo;omega) (cap.down (by unfold suffixCost;omega))
  have budget:=charge legal (Pulse.delta sc u s)
  obtain ⟨o,j,r,ans,l⟩:=Terminal.native e C L weights sc pos (ready a c table bound input got)
    (got.same.trans empty) rfl sy (cap.down (by unfold suffixCost;omega))
  exact ⟨_,_,run.append r,ans.trans (Terminal.decode _).symm,by unfold suffixCost;omega⟩

def initArgs : List Atom := [.set 6 13,.set 7 13]
def load (T : TensorBlocks.Table) := block initArgs ;;ₜ Seal.restore T

theorem start (legal : u.Legal)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X) :
    ∃Y,Runs (load T) X Y (2+Seal.fee u.n) ∧
     (∀j,13≤j→Y.ix j=X.ix j) ∧ Terminal.Loaded u (directory T u.n) (physical u.n) Y [] := by
  let Z := after X initArgs
  have fix (j : Nat) (l : 13≤j) : Z.ix j=X.ix j := by
    simp [Z,initArgs,after,act,RollCode.setI,ParityMachine.put,show j≠6 by omega,show j≠7 by omega]
  have arg : Seal.ListAt Z [] := ⟨Nat.le_refl _,rfl,trivial⟩
  have hi : 13≤Seal.slot (directory T u.n) (physical u.n):=by unfold Seal.slot directory header;omega
  obtain ⟨y,r,f,l⟩:=Seal.restoreRun (T:=T) legal ((fix _ (by unfold header;omega)).trans dim)
    ⟨(fix _ hi).trans archive.1,(fix _ (Nat.le_succ_of_le hi)).trans archive.2⟩ arg
  exact ⟨y,(straight X initArgs).seq r,fun j l=>(f j l).trans (fix j l),l⟩

#print axioms issue
#print axioms start
end WordRAM.FieldCPU.Pull
