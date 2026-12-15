import WordFieldPullOpen
import WordSalaryReceive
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



open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}

def blockAt (T : TensorBlocks.Table) (front back : List Code) :=
  program T (front++receive front.length) back

def budget (u : Input F P) := 22+905*grand u + total u

theorem budget_le (legal : u.Legal) : budget u≤7750*(u.n*u.n) := by
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : count u≤u.n := by have:=legal.2.1;unfold count Input.n at *;omega
  have tot : grand u≤2*u.n := by have:=legal.2.1;unfold grand;omega
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n n
  have := total_le legal
  unfold budget
  omega

theorem terminal (C : Codec F f) (weights : Ix b→Word b) (legal : u.Legal)
    (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t (directory T u.n) (physical u.n) X s.line name)
    (bound : ∀i∈s.line.desk.shelf.axes,name i<physical u.n)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X)
    (width : 0<w) (cap : grand u≤R*w)
    (setup : Setup H.env Q.origin d R w) (countAt : atReg H.env .terms (grand u))
    (tab : TripleTable H V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner)
    (empty : x.result=[])
    (pre : Start (blockAt T front back) u (pack x X front.length) n)
    (space : Small b (n+budget u)) :
    ∃o j, Native.Run C (env C u weights) (blockAt T front back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤7750*(u.n*u.n) := by
  let head:=front++receive front.length
  let dst:=destAt T head.length
  let tail:=place (load T) head.length dst++(suffixAt dst++back)
  have eq : blockAt T front back=front++receive front.length++tail:=by
    simp only [blockAt,program,link,tail,head,dst,List.append_assoc]
  have pos : front.length≤n:=pre.moves.1
  obtain ⟨L,j,r,z,_,info,_,_,_,words,_⟩:=dispatch (C:=C) (I:=env C u weights)
    (σ:=lower b C (pack x X front.length)) front tail
    (space.down (by unfold budget;omega)) (space.down (by unfold budget;omega))
    width cap setup countAt a c tab common
  rw [←eq] at r
  have len : head.length=front.length+12:=by rw [show head=front++receive front.length from rfl,
      List.length_append,spanAt]
  have start : Start (program T head back) u (pack x X head.length) (n+12) :=
    ⟨⟨by change head.length≤n+12;omega,fun i=>Nat.le_trans (pre.moves.2 i) (Nat.le_add_right ..)⟩,
      Nat.le_trans pre.prog (Nat.le_add_right ..),Nat.le_trans pre.rows (Nat.le_add_right ..),
      Nat.le_trans pre.pairs (Nat.le_add_right ..),Nat.le_trans pre.columns (Nat.le_add_right ..)⟩
  have data : Banked L (Pulse.delta sc u s) d (count u) := by
    refine ⟨info.target,fun i l=>words i (by unfold grand;omega),?_⟩
    intro i _
    have:=Pulse.small (B:=s.line.desk.shelf.B) (xs:=reals sc u s.harvest) i
    unfold Pulse.delta;omega
  obtain ⟨o,i,out,ans,li⟩:=opened C weights legal a c table bound dim archive data empty start
    (space.down (by unfold budget;omega))
  rw [←len] at r
  change Native.Run C _ (blockAt T front back) (state C H (pack x X front.length))
    (.step (state C L (pack x X head.length))) j at r
  exact ⟨o,_,r.append out,ans,Nat.le_trans (by unfold budget;omega : j+i≤budget u) (budget_le legal)⟩

#print axioms terminal
end WordRAM.FieldCPU.Pull
