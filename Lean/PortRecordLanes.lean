import PortRecordScale

/-! Compute all high-water offsets by a single parallel pass of
fixed-stride counters. Descriptors follow the winners with one
spare word; there are four spare words before the sort keys. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

def seeds : List Atom := [.mov 87 97,.mov 71 97,.mov 72 97,.mov 70 97,.mov 74 97,.lit 96 0]
def strides : List Atom := [
  .inc 87,.inc 87,.inc 87,.inc 87,
  .inc 71,.inc 71,
  .inc 72,.inc 72,.inc 72,.inc 72,.inc 72,.inc 72,.inc 72,.inc 72,
  .inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,
  .inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,.inc 74,
  .inc 96]
def lanes := block seeds ;;ₚ loop (.le 94 96) (block strides)

structure Offset (x y : Ctrl F P) (w i : Nat) : Prop extends Local x y where
  width : y.index 94=w
  count : y.index 96=i
  table : y.index 87=x.index 97+4*i
  leaf : y.index 71=x.index 97+2*i
  parent : y.index 72=x.index 97+8*i
  keys : y.index 70=x.index 97+12*i
  endKey : y.index 74=x.index 97+18*i

variable {F P : Type} {x y z : Ctrl F P} {w i : Nat}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem beginAt (p : Power x y w) (sc : Scalars P) :
    Offset x (after sc y seeds) w 0 := by
  have same := p.keep _ (by decide : 97<59 ∨ 96<97)
  refine ⟨?_,p.one,rfl,same,same,same,same,same⟩
  simp only [seeds,after,act]
  repeat' apply Local.set (ok:=by decide)
  exact p.toLocal

omit [DecidableEq F] [DecidableLE P] in
theorem Offset.advance (p : Offset x y w i) (sc : Scalars P) :
    Offset x (after sc y strides) w (i+1) := by
  refine ⟨?_,p.width,congrArg Nat.succ p.count,?_,?_,?_,?_,?_⟩
  · simp only [strides,after,act]
    repeat' apply Local.set (ok:=by decide)
    exact p.toLocal
  · change y.index 87+4=x.index 97+4*(i+1)
    rw [p.table];omega
  · change y.index 71+2=x.index 97+2*(i+1)
    rw [p.leaf];omega
  · change y.index 72+8=x.index 97+8*(i+1)
    rw [p.parent];omega
  · change y.index 70+12=x.index 97+12*(i+1)
    rw [p.keys];omega
  · change y.index 74+18=x.index 97+18*(i+1)
    rw [p.endKey];omega

theorem fill (p : Power x y w) :
    ∃ z, Runs sc u lanes y z (47*w+7) ∧ Offset x z w w := by
  obtain ⟨z,r,a⟩ := iterate (sc:=sc) (u:=u) (body:=block strides) (d:=.le 94 96)
    (n:=w) (k:=45) (fun i z => Offset x z w i) (beginAt p sc)
    (fun i lt f b => ⟨by rw [test,b.width,b.count];omega,
      _,straight sc u f strides,b.advance sc⟩)
    (fun f b => by rw [test,b.width,b.count];omega)
  exact ⟨_,((straight sc u y seeds).seq r).mono (by change 6+(w*(45+2)+1) ≤ _;omega),a⟩

#print axioms beginAt
#print axioms Offset.advance
#print axioms fill

end PortRecordScale
