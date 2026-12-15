import WordFieldPullTerminal
namespace WordRAM.FieldCPU.Debt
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
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}


def score (B : List Nat) (i : Nat) :=
  ParityDefect.defect B ((List.range i).map pair)

theorem value (ev : u.m%2=0) : score s.line.desk.shelf.B (grand u)=s.debt u := by
  have eq : graph u=(List.range (grand u)).map pair := by
    change ParityCollision.lines u++SinglePortStart.units u=_
    rw [ParityPriceDigits.listed,grand,List.range_add,List.map_append,List.map_map]
    apply congrArg (_++·)
    unfold SinglePortStart.units
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,pair,SinglePortStart.root,count,Input.n]
    congr 1 <;> omega
  rw [Sheet.debt,eq];rfl

theorem succ (B : List Nat) (i : Nat) :
    score B (i+1)=score B i + (ParityDefect.single B (pair i)).toNat := by
  unfold score ParityDefect.defect
  rw [List.range_succ,List.map_append,List.filter_append,List.length_append]
  cases h : ParityDefect.single B (pair i) <;> simp [h]

def change? (a b : Nat) : Nat := if a=0 ∧ b≠0 then 1 else 0

def read (X : Tape F) (R i : Nat) := X.ix (X.ix (R+i)+1)

theorem detected (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (tab : Directory b t D N X s.line name) (lt : i<grand u) :
    change? (read X (D+14*N) (2*i)) (read X (D+14*N) (2*i+1)) =
       (ParityDefect.single s.line.desk.shelf.B (pair i)).toNat := by
  have live:=(WordAudit.renewal a c).restart.contact
  have m : pair i∈graph u:=PortLaunch.fullPair a.state.even lt
  have side (j : Nat) (real : j∈ParityBud.ends (graph u)) :
      read X (D+14*N) j=0 ↔ j∈s.line.desk.shelf.B := by
    have p : j∈s.line.desk.shelf.axes:=Desk.realAxis (live.phase.base.armed.ready.table.part.subset real)
    change X.ix (X.ix (Pane.key D N j)+1)=0 ↔ _
    rw [tab.ptr _ p,(tab.hdr _ p).row]
    exact live.phase.base.bareBit real
  obtain ⟨l,r⟩:=PortChart.Exit.bothEnds m
  have one : ParityDefect.single s.line.desk.shelf.B (pair i)=true→2*i+1∉s.line.desk.shelf.B :=
    fun h=>(live.roots _ m h).1
  simp only [change?,ne_eq,side (2*i) l,side (2*i+1) r]
  by_cases e : 2*i∈s.line.desk.shelf.B <;> by_cases o : 2*i+1∈s.line.desk.shelf.B <;>
    simp [ParityDefect.single,pair,e,o] at one ⊢

def clear : List Atom := [.set 11 0,.set 12 0]
def bump : List Atom := [.set 12 0,.inc 14]
def probe := .loop 13 11 (block clear) ;;ₜ .loop 13 12 (block bump)

theorem binary (zero : X.ix 13=0) :
    ∃ Y,Runs probe X Y 10 ∧ Y.mem=X.mem ∧
      (∀j,j≠11→j≠12→j≠14→Y.ix j=X.ix j) ∧ Y.ix 14=X.ix 14+change? (X.ix 11) (X.ix 12) := by
  by_cases e : X.ix 11=0
  · have a : Runs (.loop 13 11 (block clear)) X X 5 := ⟨_,.stop (by omega),by decide⟩
    by_cases o : X.ix 12=0
    · exact ⟨X,a.seq (show Runs (.loop 13 12 (block bump)) X X 5 from
        ⟨_,.stop (by omega),by decide⟩),rfl,fun _ _ _ _=>rfl,by simp [change?,o]⟩
    let Y := after X bump
    obtain ⟨j,r,l⟩:=straight X bump
    have b : Runs (.loop 13 12 (block bump)) X Y 5 :=
      ⟨_,.again (by omega) r (.stop (by change 0≤_;omega)),by change j≤2 at l;omega⟩
    refine ⟨Y,a.seq b,rfl,?_,?_⟩
    · intro j _ h k;simp [Y,bump,after,act,setI,ParityMachine.put,h,k]
    simp [Y,bump,after,act,setI,ParityMachine.put,change?,e,o]
  let Y := after X clear
  obtain ⟨j,r,l⟩:=straight X clear
  have a : Runs (.loop 13 11 (block clear)) X Y 5 :=
    ⟨_,.again (by omega) r (.stop (by change 0≤_;omega)),by change j≤2 at l;omega⟩
  have b : Runs (.loop 13 12 (block bump)) Y Y 5 :=
    ⟨_,.stop (by change 0≤_;omega),by decide⟩
  refine ⟨Y,a.seq b,rfl,?_,?_⟩
  · intro j h k _;simp [Y,clear,after,act,setI,ParityMachine.put,h,k]
  simp [Y,clear,after,act,setI,ParityMachine.put,change?,e]

#print axioms detected
#print axioms binary
end WordRAM.FieldCPU.Debt
