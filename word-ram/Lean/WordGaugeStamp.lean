import WordGaugePatch
namespace WordOrbit.Stamp
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

open PortBill (physical)
open Address (axes Room)
variable {g : Birth F P} {loss : Option Nat} {gate : Option (Birth F P)}

theorem spare_old (h : Patch w W loss gate) :
    Desk.spare W.cs≤Desk.spare w.cs+charge gate := by
  have lim : Desk.spare (rest w.cs loss)≤Desk.spare w.cs :=
    Packed.spare (fun _ m=>Desk.spareGt (sub _ _ m))
  rw [h.order]
  cases gate
  · exact lim
  change Desk.spare (_::_)≤Desk.spare w.cs+1
  rw [Desk.spare];omega

theorem startBound (a : Ready sc u x) (tr : Tracked u x D) (h : Dense (span u) x.book) :
    Room u D (Desk.spare x.book.cs) := by
  have r:=Room.init a tr
  have c := Compact.Indexed.station a.state.mounted.st a.state.even
  have e := c.all.length_eq
  rw [Compact.count,Compact.capacity] at e
  have len : Desk.spare x.book.cs≤x.book.cs.length:=Packed.spare (fun _ m=>List.mem_range.mp (h.1 ▸ m))
  unfold Room axes at *
  omega

theorem stage (q : Paid T sc u x D n) : Room u D (Desk.spare x.book.cs) := by
  induction q with
  | start ok tr => exact startBound (seed ok).ok tr (Packed.start ok)
  | @move _ _ _ _ _ _ _ _ _ p ih =>
    obtain ⟨_,_,a,fee⟩:=paid p
    have :=spare_old a
    unfold Room at *
    omega
  | @renew _ _ _ c _ busy tr _ => exact startBound (cycle c).2.2.2.2.1 tr (Packed.renew c)

theorem capacity (legal : u.Legal) (h : Reach T sc u x) :
    Desk.spare x.book.cs≤physical u.n ∧ ∀k∈x.book.cs, k<physical u.n ∧
      (x.book.link k).1<physical u.n ∧ (x.book.link k).2<physical u.n := by
  have len := (Packed.high legal h).2
  obtain ⟨D,n,m⟩:=h
  have b:= (stage m).bound m.valid.2.1
  have c:= (WordAudit.sizes legal).2.1
  have bound : Desk.spare x.book.cs≤physical u.n:=by omega
  refine ⟨bound,fun k mk=>⟨Nat.lt_of_lt_of_le (Desk.spareGt mk) bound,?_,?_⟩⟩
  all_goals
    apply len
    apply m.valid.1.state.mounted.st.rowOrder.mem_iff.mpr
    apply List.mem_append_right
    apply ParityTight.ends_iff.mpr
    exact ⟨x.book.link k,List.mem_map_of_mem mk,by simp⟩

theorem Patch.new (p : Patch w W loss (some g)) :
    Desk.spare (rest w.cs loss)∈W.cs := by
  rw [p.order];exact List.mem_cons_self ..

theorem Patch.bounds (p : Patch x.book y.book loss (some g)) (legal : u.Legal)
    (h : Reach T sc u y) :
    Desk.spare (rest x.book.cs loss)<physical u.n ∧ g.link.1<physical u.n ∧ g.link.2<physical u.n ∧
      g.tip<physical u.n ∧ g.bud<physical u.n := by
  obtain ⟨a,b,c⟩ := (capacity legal h).2 _ p.new
  rw [(p.born _ rfl).2] at b c
  refine ⟨a,b,c,?_⟩
  unfold Birth.link joint at b c
  split at b <;> simp_all

#print axioms stage
#print axioms capacity
#print axioms Patch.bounds
end WordOrbit.Stamp
