import WordFieldDebtRoute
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

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}

def visit (T : TensorBlocks.Table) (front : List Code) (no : Nat) :=
  head T front++fork (cut T front.length+2) no

def whole (T : TensorBlocks.Table) (front : List Code) (no : Nat) (back : List Code) :=
  Pull.blockAt T (visit T front no) back

theorem visitLen (T : TensorBlocks.Table) (front : List Code) (no : Nat) :
    (visit T front no).length=cut T front.length+2 := by
  rw [visit,List.length_append,length];rfl

theorem first (T : TensorBlocks.Table) (front : List Code) (no : Nat) (back : List Code) :
    ∃ tail, whole T front no back=program T front (visit T front no).length no tail := by
  rw [visitLen]
  simp only [whole,Pull.blockAt,Pull.program,program,link]
  simp only [visit,head,List.append_assoc]
  exact ⟨_,rfl⟩

theorem live (C : Codec F f) (weights : Ix b→Word b)
    (legal : u.Legal) (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t (directory T u.n) (physical u.n) X s.line name)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X)
    (pre : Start (whole T front no back) u (pack x X front.length) n)
    (space : Small b (n+5780*u.n)) (busy : 0<(s.reenter sc u).debt u) :
    ∃Y j, Frame X Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 ∧
       Native.Run C (env C u weights) (whole T front no back)
         (state C H (pack x X front.length)) (.step (state C H (pack x Y no))) j ∧
       Start (whole T front no back) u (pack x Y no) (n+j) ∧ j≤5780*u.n ∧
       Directory b t (directory T u.n) (physical u.n) Y s.line name ∧
       Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  obtain ⟨tail,eq⟩:=first T front no back
  rw [eq] at pre ⊢
  have o:=route (H:=H) C weights legal a c table dim archive pre space
  simp only [ite_eq_right (Nat.ne_of_gt busy)] at o
  obtain ⟨Y,j,f,h,k,r,p,l⟩:=o
  exact ⟨Y,j,f,h,k,r,p,l,directoryOn table f,f.resident dim archive⟩

theorem finish (C : Codec F f) (weights : Ix b→Word b) (legal : u.Legal)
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
    (pre : Start (whole T front no back) u (pack x X front.length) n)
    (space : Small b (n+13530*(u.n*u.n))) (done : (s.reenter sc u).debt u=0) :
    ∃o j, Native.Run C (env C u weights) (whole T front no back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤13530*(u.n*u.n) ∧ u.right (reveal o) := by
  obtain ⟨tail,eq⟩:=first T front no back
  rw [eq] at pre
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  have o:=route (H:=H) C weights legal a c table dim archive pre (space.down (by omega))
  simp only [done,ite_true,←eq] at o
  obtain ⟨Y,j,f,_,_,r,p,l⟩:=o
  obtain ⟨h,k⟩:=f.resident dim archive
  have cost := Pull.budget_le legal
  change Start (Pull.blockAt T (visit T front no) back) u _ _ at p
  obtain ⟨ans,i,out,got,le⟩:=Pull.terminal C weights legal a c (directoryOn table f) bound
    h k width cap setup countAt tab common empty p (space.down (by omega))
  have valid : u.right (s.harvest.result sc u):=(WordAudit.renewal a c).compact.terminal done
  exact ⟨_,_,r.append out,got,by omega,by rw [got];exact valid⟩

#print axioms live
#print axioms finish
end WordRAM.FieldCPU.Debt
