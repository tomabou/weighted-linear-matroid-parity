import WordFieldBirthShape
import WordFieldBirthGate
import WordHighPlan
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


open WordRAM.Native.Centers (axisPrice chargeBook)
open Affine (oldTip oldTip_exact)

theorem marked (a₀:Ready sc u z) (a:Ready sc u x) (h:Stable z.book x)
    (m:i∈axes x) (off:x.line.desk.s.g.role i≠.plus)
    (own:x.line.mark (x.line.desk.s.g.block i)=some d) (up:x.line.desk.s.g.role d=.plus):
    i∈axes z ∧ oldTip z d∈axes z ∧
    H x.book i+x.line.desk.s.g.h d=axisPrice z.book i-axisPrice z.book (oldTip z d):=by
  have st:=a.state.mounted.st
  obtain ⟨k,mk,eq,_,cover⟩:=Gauge.Signed.markTop st own
  have fee:=markedStart a mk eq own
  change x.book.stalk k=d at eq
  have marker:=st.escrow.marks _ _ own
  have home:=(st.escrow.toNetwork.stalk mk).2.1
  rw [eq] at home
  have live:¬Sealed x.line x.book k:=by
    rintro ⟨_,e,me,minus⟩
    have de:=Option.some.inj (own.symm.trans ((congrArg x.line.mark
      (marker.2.1.symm.trans home)).trans me))
    exact Role.noConfusion (up.symm.trans ((congrArg x.line.desk.s.g.role de).trans minus))
  have on:=(cover i m).mpr ⟨rfl,fun e=>off (e.symm ▸ up)⟩
  have stable:=h.2 _ mk live _ on
  have now:=Slice.docket st a.state.mounted.stock.cab
  have old:=Slice.docket a₀.state.mounted.st a₀.state.mounted.stock.cab
  have vis:=naked st up (by rw [marker.2.1,own])
  rw [relPrice,now.fromTip mk,fee] at stable
  obtain ⟨m₀,s,l⟩:=h.1 k mk live
  have dest:=oldTip_exact a₀ m₀ (d:=d) (by unfold Books.stalk at eq ⊢;rwa [s,l] at eq)
  rw [s] at on
  have tipOn:=(old.both m₀).1
  have base:=a₀.state.mounted.st.escrow.loc.scope
  obtain ⟨r,_,_,root⟩:=Gauge.Word.common a₀.state.mounted.stock.cab.top m₀
  rw [dest]
  refine ⟨base k m₀ i on,base k m₀ _ tipOn,?_⟩
  rw [axisPrice,ite_eq_left (List.any_eq_true.mpr ⟨_,m₀,on⟩),axisPrice,
    ite_eq_left (List.any_eq_true.mpr ⟨_,m₀,tipOn⟩),chargeBook,chargeBook,root _ on,root _ tipOn,vis]
  unfold relPrice at *
  grind only

def Source (z x y:Sheet F P) (i:Nat) :=
  i∈axes x ∧
   ((x.line.desk.s.g.role i=.idle ∧ offset y i=x.line.desk.s.g.h i-now y) ∨
    (x.line.desk.s.g.role i≠.idle ∧
      ((¬Marked x.line i ∧ ∃r,x.line.desk.s.prev (x.line.desk.s.g.block i)=some r ∧
        x.line.desk.s.g.role r=.plus ∧ offset y i= -offset x r-now y-now y) ∨
       (∃d,x.line.mark (x.line.desk.s.g.block i)=some d ∧ x.line.desk.s.g.role d=.plus ∧
          i∈axes z ∧ oldTip z d∈axes z ∧ offset y i=axisPrice z.book i-axisPrice z.book (oldTip z d)
            -offset x d-now y-now y))))

theorem source (a₀:Ready sc u z) (h:Stable z.book x)
    (tr:Debit a D y E b) (mem:i∈birth x y) : Source z x y i:=by
  have before:=a.state.mounted.st
  have t:=tr.after.state.mounted.st
  obtain ⟨m,neg⟩:=List.mem_filter.mp mem
  have pos:=(membership tr.after).mp m
  have off:x.line.desk.s.g.role i≠.plus:=fun e=>(_root_.of_decide_eq_true neg : i∉plus x) ((membership a).mpr e)
  have atMark (mi:i∈axes x) (mark:Marked x.line i) (val:y.line.desk.s.g.h i=H x.book i+(now x-now y)):
      Source z x y i:=by
    obtain ⟨d,own,up⟩:=mark
    obtain ⟨axis,tipOld,price⟩:=marked a₀ a h mi off own up
    refine ⟨mi,.inr ⟨?_,.inr ⟨d,own,up,axis,tipOld,?_⟩⟩⟩
    · intro idle
      exact Role.noConfusion (up.symm.trans (WordRelative.Signed.leaf a.state.toRoundInvariant mi idle own).1)
    unfold offset
    unfold now at val
    unfold now
    grind only
  rcases exposed tr pos off with ⟨mi,old,Hsame,T⟩|⟨mi,d,own,up,p⟩
  · rcases old with cand|idle
    · by_cases mark:Marked x.line i
      · apply atMark mi mark
        rw [Hsame,before.escrow.ledger.prices _ cand,now,now,T]
        change H x.book i=_;grind only
      obtain ⟨r,prev,plus,tight⟩:=gate before cand off mark
      refine ⟨mi,.inr ⟨before.armed.ready.live.notIdle cand,.inl ⟨mark,r,prev,plus,?_⟩⟩⟩
      unfold offset now;grind only
    exact ⟨mi,.inl ⟨idle,by unfold offset now;rw [Hsame]⟩⟩
  exact atMark mi ⟨d,own,up⟩ ((t.escrow.ledger.prices _ (t.armed.ready.live.book.candidate pos)).trans p)

#print axioms source
end WordOrbit.Raw.Birth
