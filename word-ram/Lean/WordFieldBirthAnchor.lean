import WordFieldBirthSource
namespace WordOrbit.Raw.Birth
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T:TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t r : Nat} {δ : ParityPrice.Lex P} {c : Cutout}
open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud BoardCalendar BoardWalk
open WordRelative.Source WordRelative


open WordRAM.Native.Centers (axisPrice chargeBook tinyTip tinyPrice dk)
open WordRAM.Native.Low32.Flat (key key_mem top)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative.Signed (Tiny)
open Affine (oldTip oldTip_exact)

theorem earlier (rd:Ready sc u x) (jt:j<x.book.cs.length) (on:x.book.sets (key x.book j) i=true)
    (m:k∈x.book.cs) (cover:x.book.sets k i=true)
    (stop:top 0 x.book i x.book.cs.length=0+2*j+1):ParityConnectGate.Below x.book.sets (key x.book j) k:=by
  obtain ⟨t,ht,eq⟩:=List.mem_iff_getElem.mp m
  have same:x.book.cs[t]=key x.book t:=by simp [key,List.getElem?_eq_getElem ht]
  rw [←eq,same] at cover ⊢
  have le:t≤j:=by
    have e (l:Nat) (h:t<l) (stop:top 0 x.book i l=0+2*j+1):t≤j:=by
      induction l with
      | zero=>omega
      | succ l ih=>
        rw [top] at stop
        split at stop
        · omega
        rename_i missing
        have ne:l≠t:=by intro eq;subst l;exact missing cover
        exact ih (by omega) stop
    exact e _ ht stop
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · have ord:=WordTree.ordered (dk rd).shape
    have agree:=List.pairwise_iff_getElem.mp ord t j ht jt lt
    rw [same,show x.book.cs[j]=key x.book j by simp [key,List.getElem?_eq_getElem jt]] at agree
    intro l ml
    exact (agree _ _ on ml).symm.trans cover
  intro l ml;exact ml

theorem interval (rd:Ready sc u x) (m:k∈x.book.cs) (cover:x.book.sets k i=true) :
    Tiny sc u 12 (relPrice x.book k i):=by
  rcases WordRAM.Native.Centers.axisShift (dk rd) i 0 with ⟨_,off⟩|⟨j,jt,stop,on,pay⟩
  · exact False.elim (Bool.false_ne_true ((off _ m).symm.trans cover))
  have mj:=key_mem jt
  have above:=earlier rd jt on m cover stop
  obtain ⟨f,t,_,v⟩:=ascend rd mj (atChild rd mj (Or.inl rfl)) m above
  have a:Tiny sc u 4 (relPrice x.book k (tip x.book (key x.book j))):=
    ⟨_,WordRelative.joined v v,fun l=>by have:=t l;omega⟩
  have valid:=rd.state.mounted.st.escrow.loc.scope _ m _ cover
  have b:=WordRelative.Signed.interiorTag rd.state.toRoundInvariant valid ⟨_,m,cover⟩
  have c:=tinyPrice rd mj
  have eq:relPrice x.book k i=relPrice x.book k (tip x.book (key x.book j))+x.book.p i+
      -x.book.p (tip x.book (key x.book j)):=by
    obtain ⟨r,_,_,root⟩:=Gauge.Word.common (dk rd).shape mj
    rw [chargeBook,chargeBook,root i on,root _ ((dk rd).both mj).1] at pay
    unfold relPrice at *
    grind only
  rw [eq]
  exact (a.add b).add c.neg

theorem anchor (rd:Ready sc u x) (m:k∈x.book.cs) (cover:x.book.sets k i=true) :
    Tiny sc u 12 (axisPrice x.book i) ∧ Tiny sc u 4 (axisPrice x.book (tip x.book k)) ∧
    Tiny sc u 12 (axisPrice x.book i-axisPrice x.book (tip x.book k)):=by
  have on:=((dk rd).both m).1
  have a:=tinyTip rd m
  rw [axisPrice,ite_eq_left (List.any_eq_true.mpr ⟨_,m,cover⟩),axisPrice,
      ite_eq_left (List.any_eq_true.mpr ⟨_,m,on⟩)]
  obtain ⟨r,mr,above,root⟩:=Gauge.Word.common (dk rd).shape m
  rw [chargeBook,chargeBook,root _ cover,root _ on]
  refine ⟨interval rd mr (above i cover),by rwa [chargeBook,root _ on] at a,?_⟩
  rw [show relPrice x.book r i-relPrice x.book r (tip x.book k)=relPrice x.book k i by
    unfold relPrice;grind only]
  exact interval rd m cover

#print axioms anchor
end WordOrbit.Raw.Birth
