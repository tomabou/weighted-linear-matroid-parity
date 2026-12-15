import WordFieldDebt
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

def clean (i : Nat) := i≠7 ∧ i≠8 ∧ (i<10 ∨ 15<i)

structure Frame (X Y : Tape F) : Prop where
  mem : Y.mem=X.mem
  fixed : ∀i, clean i→Y.ix i=X.ix i

theorem Frame.trans (x : Frame X Y) (y : Frame Y Z) : Frame X Z :=
  ⟨y.mem.trans x.mem,fun i h=>(y.fixed i h).trans (x.fixed i h)⟩

def load : List Atom := [.inc 7,
  .get 11 10,.inc 11,.get 11 11,.inc 10,
  .get 12 10,.inc 12,.get 12 12,.inc 10]

structure Point (X Y : Tape F) (i : Nat) (R : Nat) (B : List Nat) (u : Input F P) : Prop
    extends Frame X Y where
  cur : Y.ix 7=2*u.g+i
  limit : Y.ix 8=3*count u
  col : Y.ix 10=R+2*i
  zero : Y.ix 13=0
  two : Y.ix 15=2
  acc : Y.ix 14=score B i

theorem side (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (tab : Directory b t D N X s.line name)
    (m : j∈ParityBud.ends (graph u)) :
    16≤X.ix ((D+14*N)+j)+1 := by
  have live:=(WordAudit.renewal a c).restart.contact
  have e : j∈s.line.desk.shelf.axes:=Desk.realAxis (live.phase.base.armed.ready.table.part.subset m)
  change 16≤X.ix (Pane.key D N j)+1
  rw [tab.ptr _ e];have:=(tab.hdr _ e).base;omega

theorem step (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (tab : Directory b t D N X s.line name) (lt : i<grand u)
    (p : Point X Y i (D+14*N) s.line.desk.shelf.B u) :
    ∃Z,Runs (block load ;;ₜ probe) Y Z 19 ∧ Point X Z (i+1) (D+14*N) s.line.desk.shelf.B u := by
  let R:=D+14*N
  let B:=s.line.desk.shelf.B
  let W:=after Y load
  have keep (j : Nat) (l : 16≤j) : Y.ix j=X.ix j:=p.fixed j (by unfold clean;omega)
  have lo : 16≤R:=by have:=tab.lo;unfold R;omega
  have m : pair i∈graph u:=PortLaunch.fullPair a.state.even lt
  obtain ⟨l,r⟩:=PortChart.Exit.bothEnds m
  have left:=side (j:=2*i) a c tab l
  have right:=side (j:=2*i+1) a c tab r
  have w (j : Nat) (o : j≠7) (t : j≠10) (f : j≠11) (g : j≠12) : W.ix j=Y.ix j:=by
    simp [W,load,after,act,setI,ParityMachine.put,o,t,f,g]
  have l₁ : W.ix 11=read X R (2*i) := by
    have h : 16≤Y.ix 10:=by rw [p.col];omega
    have hh : 16≤Y.ix (Y.ix 10)+1 := by rw [keep _ h,p.col];exact left
    simp only [W,load,after,act,setI,ParityMachine.put]
    change _=X.ix (X.ix ((D+14*N)+2*i)+1)
    have:=keep _ h;have:=keep _ hh;have:=p.col
    grind only
  have l₂ : W.ix 12=read X R (2*i+1) := by
    have h : 16≤Y.ix 10+1:=by rw [p.col];omega
    have g : Y.ix 10+1=D+14*N+(2*i+1):=by rw [p.col,Nat.add_assoc]
    have hh : 16≤Y.ix (Y.ix 10+1)+1 := by rw [keep _ h,g];exact right
    simp only [W,load,after,act,setI,ParityMachine.put]
    change _=X.ix (X.ix ((D+14*N)+(2*i+1))+1)
    have:=keep _ h;have:=keep _ hh
    grind only
  obtain ⟨Z,ev,mem,f,ct⟩:=binary ((w 13 (by decide) (by decide) (by decide) (by decide)).trans p.zero)
  refine ⟨Z,(straight Y load).seq ev,⟨p.toFrame.trans ⟨mem,?_⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j e;unfold clean at e
    exact (f _ (by omega) (by omega) (by omega)).trans (w _ (by omega) (by omega) (by omega) (by omega))
  · rw [f _ (by decide) (by decide) (by decide)]
    change Y.ix 7+1=_
    rw [p.cur,Nat.add_assoc]
  · rw [f _ (by decide) (by decide) (by decide)];exact p.limit
  · rw [f _ (by decide) (by decide) (by decide)]
    change Y.ix 10+1+1=_
    rw [p.col];omega
  · rw [f _ (by decide) (by decide) (by decide)];exact p.zero
  · rw [f _ (by decide) (by decide) (by decide)];exact p.two
  rw [ct,l₁,l₂,detected a c tab lt,succ,w _ (by decide) (by decide) (by decide) (by decide),p.acc]

#print axioms step
end WordRAM.FieldCPU.Debt
