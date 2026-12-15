import WordFieldRosterAssigned
import WordGaugeStamp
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


def Exposure (u:Input F P) (x:Sheet F P) (D:Record):=
  Desk.spare x.book.cs≤x.book.cs.length+removals D ∧
  x.stamp≤span u+2*(x.book.cs.length+removals D)

theorem exposureStart (a:Ready sc u x) (h:Dense (span u) x.book) : Exposure u x D := by
  have l:Desk.spare x.book.cs≤x.book.cs.length:=Packed.spare (fun _ m=>List.mem_range.mp (h.1 ▸ m))
  have z:=(Compact.Indexed.station a.state.mounted.st a.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at z
  have m:x.stamp≤(axes x).length:=Packed.spare (fun _ m=>Packed.bound h a m)
  unfold Exposure axes at *;omega

theorem exposureStep (p:Debit a D y E b) (tr:Tracked u x D) (busy:0<x.debt u)
    (e:a.step=some y) (h:Exposure u x D) : Exposure u y E := by
  obtain ⟨gate,pa,_,_,_⟩:=canonical p
  have sz:=spare_old pa
  have fee:=p.retires
  have len:x.book.cs.length+charge gate+removals D≤y.book.cs.length+removals E:=by
    rw [pa.order]
    have l:x.book.cs.length≤(rest x.book.cs (Snapshot.loss x b)).length+b.releases:=by
      unfold Snapshot.loss
      split
      · simp [rest]
      cases x.book.winner x.pre.line.desk x.pre.line.mark with
      | none=>simp [rest]
      | some k=>
        by_cases mk:k∈x.book.cs
        · rw [rest,List.length_erase_of_mem mk];omega
        rw [rest,List.erase_of_not_mem mk];omega
    cases gate <;>simp only [charge,next,Option.isSome_none,Option.isSome_some,Bool.toNat_false,Bool.toNat_true,
      Bool.false_eq_true,ite_true,ite_false,List.length_cons] <;>omega
  obtain ⟨first,last⟩:=h
  refine ⟨by omega,?_⟩
  apply Packed.spare
  intro i m
  have inside: i∈axes x → i<span u+2*(y.book.cs.length+removals E):=by
    intro q
    have z:i<x.stamp:=Desk.spareGt q
    omega
  cases gate with
  | none=>
    have hold:=(full p.after).mem_iff.mp m
    rw [afterDrop pa] at hold
    apply inside;apply (full a).mem_iff.mpr
    rcases List.mem_append.mp hold with v|v
    · exact List.mem_append_left _ v
    obtain ⟨_,mk,l⟩:=ParityTight.ends_iff.mp v
    obtain ⟨j,mj,rfl⟩:=List.mem_map.mp mk
    exact List.mem_append_right _ (ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem (sub _ _ mj),l⟩)
  | some g=>
    change x.book.cs.length+1+removals D≤_ at len
    rcases List.mem_append.mp (p.after.state.mounted.st.rowOrder.mem_iff.mp m) with mr|md
    · exact inside (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_left _ mr))
    rcases List.mem_cons.mp (Packed.smallStep tr busy e md) with rfl|t
    · omega
    rcases List.mem_cons.mp t with rfl|v
    · omega
    exact inside (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_right _ v))

theorem exposed (q:Paid T sc u x D n) : Exposure u x D := by
  induction q with
  | start ok tr => exact exposureStart (seed ok).ok (Packed.start ok)
  | @move _ _ _ _ _ _ _ old e p ih => exact exposureStep p old.valid.2.1 old.valid.2.2.1 e ih
  | @renew _ _ _ c _ busy tr _ => exact exposureStart (cycle c).2.2.2.2.1 (Packed.renew c)

theorem vacancy (legal:u.Legal) (h:Reach T sc u x) (m:k∈x.book.cs) :
    2*x.line.desk.vacant+2*k+1<physical u.n:= by
  obtain ⟨D,n,q⟩:=h
  obtain ⟨_,act⟩:=q.valid.2.1
  have e:=exposed q
  obtain ⟨a,l⟩:=e
  have key:=Desk.spareGt m
  have cc:=act.removalCeiling
  have lim:=(q.valid.1.state.bounded act).2
  have z:=(Compact.Indexed.station q.valid.1.state.mounted.st q.valid.1.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at z
  have r:=(WordAudit.sizes legal).2.1
  unfold Frontline.width at lim
  unfold Sheet.stamp at l
  unfold span at *
  omega
#print axioms vacancy
end WordOrbit.Stamp
