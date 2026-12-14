import PortPriceBankFlags
import PortPriceBankFill
import PortPriceBankResolve

/-! Common invariants of the ordinary/root/padding phases. The old
price and descriptor banks stay readable after each committed output. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y : Ctrl F P} (D : Job F P)

def WalkRegs (i : Nat) : Prop :=
  i<58 ∨ i=60 ∨ i=61 ∨ i=63 ∨ i=64 ∨ 100≤i

theorem cursor_move {j old : Nat} (p : Cursor D x j old)
    (f : ∀ i, WalkRegs i → y.index i=x.index i) : Cursor D y j old := by
  refine ⟨?_,?_,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (f 51 (by unfold WalkRegs; decide)).trans p.iteration
  · exact (f 52 (by unfold WalkRegs; decide)).trans p.source0
  · exact (f 53 (by unfold WalkRegs; decide)).trans p.source1
  · exact (f 54 (by unfold WalkRegs; decide)).trans p.target.a0
  · exact (f 55 (by unfold WalkRegs; decide)).trans p.target.a1
  · exact (f 56 (by unfold WalkRegs; decide)).trans p.target.b0
  · exact (f 57 (by unfold WalkRegs; decide)).trans p.target.b1
  · exact (f 60 (by unfold WalkRegs; decide)).trans p.g
  · exact (f 61 (by unfold WalkRegs; decide)).trans p.kind
  · exact (f 64 (by unfold WalkRegs; decide)).trans p.two

theorem keepSources (s : Sources D x)
    (f : ∀ i, i<51 ∨ 100≤i → y.index i=x.index i)
    (v : ∀ i, 16≤i → i<D.bank → y.value i=x.value i)
    (t : read y (regs 0)=read x (regs 0)) (zero : y.value 4=x.value 4) :
    Sources D y := by
  have coef : 100≤D.coef := by unfold Job.coef;omega
  exact ⟨t.trans s.clock,zero.trans s.zero,fun i a b => (v i a b).trans (s.old i a b),
    s.regs.move (fun i hi => f _ (.inl (by omega))),
    fun j hj => (f _ (.inr (by omega))).trans (s.gate j hj),
    fun j hj => (f _ (.inr (by omega))).trans (s.kind j hj)⟩

theorem frozenSources (s : Sources D x) (f : Fixed x y) : Sources D y :=
  keepSources D s f.i (fun i _ _ => congrFun f.v i)
    (by apply ParityPrice.ext <;> exact congrFun f.v _) (congrFun f.v 4)

theorem pairedPrice (s : Sources D x) {j : Nat} (h : j<grand D.u)
    {a b : Nat} (e : x.index a=slot j) (f : x.index b=slot j+1) :
    read x (ptrs a b)=pairPrice D.x j := by
  obtain ⟨l,r⟩ := addressRange D j h
  apply ParityPrice.ext
  · change x.value (x.index a)=_
    rw [e]; exact s.old _ l (by omega)
  · change x.value (x.index b)=_
    rw [f]; exact s.old _ (by omega) r

theorem cursorPrice (s : Sources D x) {j old : Nat} (h : old+j<grand D.u) (p : Cursor D x j old) :
    read x (ptrs 52 53)=pairPrice D.x (old+j) := pairedPrice D s h p.source0 p.source1

theorem zeroHeader (s : Sources D x) : x.index 2=0 := s.regs.seed.2.2.1

end PortChart.PriceBank
