import PortStencilPortal
import PortResetLedger
import StencilRepeat
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One reset-bearing transition of PortMicro.Steps. The debit is the
difference of the actual before/after transcript, not a caller-supplied
reset token. A prefix (e.g. append before rotation) may use *only*
the non-rebuild credits. The reset call, all descriptor updates and
the return jump are compiled instructions.
-/
namespace PortStencilNext
open Lean.Grind PortPrefix PortResetLedger PortStencilPortal RollKernel ParityCode ParityRectRun
open RollCode (Tape pack)
open PortBill (cost)
open PhaseMachine (Bill)

def rest (b : Bill) := { b with rebuilds := 0 }
def one : Bill := ⟨0,0,1,0⟩

theorem budget {b : Bill} (h : b.rebuilds=1) (p : Bill) :
    cost b p=cost (rest b) p + cost one p := by
  have sum : b=(rest b).add one := by
    cases b
    simp only [rest,one,Bill.add,Nat.add_zero,Nat.zero_add]
    simp_all
  exact (congrArg (fun a => cost a p) sum).trans (PortMicro.additive _ _ _)

variable {F P : Type} {k n : Nat} (a : Recipe .rect (2*k) (4*k+1))
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def body (ret : Nat) (before after : Program) := wrap (StencilRepeat.cmd a) ret before after
def fee (n : Nat) := StencilRepeat.fee a (64*n)
def addr (before : Program) := (PortController.program []).length+before.length

theorem rate (hn : 0<n) :
    fee a n^(2*k) ≤ StencilRepeat.coeff a 64^(2*k) * n^(4*k+1) :=
  StencilRepeat.rate a (by decide : 0<64) hn

theorem reset (hn : 0<n) (ret c deg : Nat) (hc : 0<c)
    (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (before after : Program)
    {x : Tape F} {z : FiveStore.Store F}
    (p : StencilShape.Recyclable a.tab z (64*n) (FiveBound.width n) x) :
    ∃ y j, Segment (PortController.step (body a ret before after) sc u)
      (pack ctrl x (addr before)) (pack ctrl y ret) j ∧
      j ≤ cost one (PortFuel.prices n c deg (fee a n)) ∧
      StencilRefresh.Result a.tab z (64*n) (FiveBound.width n) x y := by
  have padded : FiveBound.width n ≤ TensorAVZ.middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,e,out⟩ := StencilRepeat.run a (by omega) padded p
  obtain ⟨j,g,le⟩ := paid hn ret c deg hc one (by decide) sc u ctrl before after e
  exact ⟨y,j,g,le,out⟩

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem transition (ret c deg : Nat) (hc : 0<c)
    (sc : Scalars P) (u : Input F P) (hn : 0<u.n)
    (ctrl : Ctrl F P) (before after : Program) {v w : Book F P}
    {b : Bill} {z : FiveStore.Store F} {x : Tape F}
    (cert : Certified u.m u.n w) (ed : Triggered u.n v w z)
    (charge : b=diff (spent u.n w) (spent u.n v) ∨ b=diff (tab u.n w) (spent u.n v))
    (p : StencilShape.Recyclable a.tab z (64*u.n) (FiveBound.width u.n) x)
    {start : Ctrl F P} {i : Nat}
    (prefixRun : Segment (PortController.step (body a ret before after) sc u)
      start (pack ctrl x (addr before)) i)
    (prefixCost : i ≤ cost (rest b) (PortFuel.prices u.n c deg (fee a u.n)))
    (post : Ctrl F P → Prop)
    (lift : ∀ y, StencilRefresh.Result a.tab z (64*u.n) (FiveBound.width u.n) x y →
       post (pack ctrl y ret)) :
    ∃ y j, Segment (PortController.step (body a ret before after) sc u) start y j ∧
      j ≤ cost b (PortFuel.prices u.n c deg (fee a u.n)) ∧ post y := by
  have h : b.rebuilds=1 := by
    rcases charge with h | h
    · rw [h]; exact (ed.due cert).1
    rw [h]; exact (ed.due cert).2
  obtain ⟨y,j,g,le,out⟩ := reset a hn ret c deg hc sc u ctrl before after p
  exact ⟨_,_,PortController.join prefixRun g,by rw [budget h];omega,lift y out⟩

theorem from_table
    (impl : ∀ k : Nat, 0<k → ∃ (b : Recipe .rect (2*k) (4*k+1)) (ret : Nat)
      (before after : Program) (c deg : Nat), 0<c ∧
        PortMicro.Uniform (body b ret before after) c deg (fee b)) : FiveMachine.Goal := by
  apply PortDriverLink.target
  intro j hj
  obtain ⟨b,ret,before,after,c,deg,_,proof⟩ := impl j hj
  exact ⟨body b ret before after,2000000*c,deg,StencilRepeat.coeff b 64,fee b,
    fun _ hn => rate b hn,PortMicro.compiled proof⟩

#print axioms budget
#print axioms rate
#print axioms reset
#print axioms transition
#print axioms from_table
end PortStencilNext
