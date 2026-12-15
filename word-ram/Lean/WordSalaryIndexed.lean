import WordSalaryCash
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

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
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

namespace Cash
open Codegen (Header Data Plan)
open Flat (Clean writing Kept At triple two base baseNext)
variable {A : Nat→Form} {c : Nat}

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p : Nat}

structure Live (sc : Scalars P) (h : Mem b) (n r : Nat) (x : Sheet F P) (dir : Nat→Nat) : Prop where
  ready : Account sc h n r x dir
  alias : Dir h (axes x) dir

theorem clean (q : Clean old h) (pre : Account sc old n r x dir) :
    Account sc h n r x dir :=
  ⟨fun _ mi=>⟨(pre.1 _ mi).1,q.keep (pre.1 _ mi).2⟩,pre.2.1,q.keep pre.2.2⟩

theorem hold (q : Held old h) (pre : Account sc old n r x dir) :
    Account sc h n r x dir :=
  ⟨fun _ mi=>⟨(pre.1 _ mi).1,q.keep (pre.1 _ mi).2⟩,pre.2.1,q.keep pre.2.2⟩

theorem initial (ok : Ready sc u x)
    (p : Header file.env n r (axes x).length o)
    (d : Given file.main (axes x) (Codegen.init x dir))
    (pre : InputAt sc n x file.main dir r 0)
    (coin : o<r ∧ Has sc file.main n o (now x))
    (inst : fetch prog σ=.execute false work) :
    ∃h fee,Run C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) fee ∧
      Shield file.main h n r ∧ Live sc h n (r+2*(axes x).length) x (pick (axes x) r) ∧
      fee≤pay n (axes x).length+1 := by
  have call (g : Mem b) (cl : Clean file.main g) (scr : Script g r (axes x) (launch x dir o)) :=
    start p.toRegisters scr (sc:=sc)
      ⟨fun _ mi=>⟨(pre.base _ mi).1,cl.keep (pre.base _ mi).2⟩,pre.zero.1,cl.keep pre.zero.2⟩
      ⟨coin.1,cl.keep coin.2⟩
  obtain ⟨h,q,e,s,dr,_,⟨_,a,b⟩,lim⟩:=
    machine p d ok.state.mounted.st.armed.ready.live.sparse.1
      (A:=launch x dir o) (fun _=>Codegen.spin_eq _ _ _ _)
      (fun g=>Account sc g n (r+2*(axes x).length) x (pick (axes x) r)) call
  refine ⟨h,q+1,.one ?_,s,⟨hold a b,dr⟩,by omega⟩
  unfold Tick;rw [inst];exact .execute e

theorem advance (step : Debit a D y E bill)
    (en : Enabled T sc u x) (room : Small b (PortBill.physical u.n))
    (p : Header file.env n r (changed x y).length o)
    (d : Given file.main (changed x y) (Codegen.edit x y dir send))
    (pre : Live sc file.main n r x dir)
    (coin : o<r ∧ Has sc file.main n o (now y))
    (agent : ∀i∈axes y,i∉axes x → send (parent y.line i)<r ∧
      Has sc file.main n (send (parent y.line i)) (Raw.offset x (parent y.line i)))
    (inst : fetch prog σ=.execute false work) :
    ∃h fee,Run C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) fee ∧
      Shield file.main h n r ∧ Live sc h n (r+2*(changed x y).length) y (after x y dir r) ∧
      fee≤pay n (changed x y).length+1 := by
  have call (g : Mem b) (cl : Clean file.main g) (scr : Script g r (changed x y) (applyAt x y dir send o)) :=
    update step p.toRegisters scr (clean cl pre.ready) ⟨coin.1,cl.keep coin.2⟩
      (fun i mi no=>⟨(agent i mi no).1,cl.keep (agent i mi no).2⟩)
  obtain ⟨h,q,e,s,dr,unchanged,⟨_,a,b⟩,lim⟩:=
    machine p d (step.after.state.mounted.st.armed.ready.live.sparse.1.filter _)
      (A:=applyAt x y dir send o) (fun _=>Codegen.edit_eq _ _ _ _ _ _)
      (fun g=>Account sc g n (r+2*(changed x y).length) y (after x y dir r)) call
  refine ⟨h,q+1,.one ?_,s,⟨hold a b,?_⟩,by omega⟩
  · unfold Tick;rw [inst];exact .execute e
  intro i mi
  unfold after;split
  next yes=> exact dr _ yes
  next no=>
    have old:=(preserved step mi no).1
    have sz:=(WordOrbit.Packed.high en.legal en.reached).2 _ old
    rw [unchanged _ (room.down (Nat.le_of_lt sz)) no]
    exact pre.alias _ old

theorem settle (ok : Ready sc u x)
    (p : Header file.env n r (axes x).length o)
    (d : Given file.main (axes x) (Codegen.stop x dir))
    (pre : Live sc file.main n r x dir)
    (coin : o<r ∧ Has sc file.main n o (now x))
    (inst : fetch prog σ=.execute false work) :
    ∃h fee,Run C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) fee ∧
      Shield file.main h n r ∧
      Dir h (axes x) (pick (axes x) r) ∧
      InputAt sc n x h (pick (axes x) r) (r+2*(axes x).length) 0 ∧
      fee≤pay n (axes x).length+1 := by
  have call (g : Mem b) (cl : Clean file.main g) (scr : Script g r (axes x) (withdraw x dir o)) :=
    close p.toRegisters scr (clean cl pre.ready) ⟨coin.1,cl.keep coin.2⟩
  obtain ⟨h,q,e,s,dr,_,⟨_,a,b⟩,lim⟩:=
    machine p d ok.state.mounted.st.armed.ready.live.sparse.1
      (A:=withdraw x dir o) (fun _=>Codegen.spin_eq _ _ _ _)
      (fun g=>InputAt sc n x g (pick (axes x) r) (r+2*(axes x).length) 0) call
  refine ⟨h,q+1,.one ?_,s,dr,⟨?_,b.zero.1,a.keep b.zero.2⟩,by omega⟩
  · unfold Tick;rw [inst];exact .execute e
  exact fun _ mi=>⟨(b.base _ mi).1,a.keep (b.base _ mi).2⟩

#print axioms initial
#print axioms advance
#print axioms settle
end Cash
end Salary
end WordRAM.Native.Low32

