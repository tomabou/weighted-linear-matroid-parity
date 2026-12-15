import WordHighResume
import WordGaugeDepthRun
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}


theorem late (d:Docket W) (hj:j<W.cs.length) (lt:j<t) (ht:t<W.cs.length) :
    W.sets (Low32.Flat.key W t) (tip W (Low32.Flat.key W j))=false := by
  have order:W.cs.Pairwise (fun a b=>¬ParityConnectGate.Below W.sets a b):=
    List.pairwise_reverse.mp d.shape.order
  have no:¬ParityConnectGate.Below W.sets (Low32.Flat.key W j) (Low32.Flat.key W t):=by
    simpa only [Low32.Flat.key,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem ht,Option.getD_some]
      using List.pairwise_iff_getElem.mp order j t hj ht lt
  exact Bool.eq_false_iff.mpr fun on=>no (d.below (key_mem hj) (key_mem ht) on)

theorem fixed (d:Docket W) (hj:j<W.cs.length) (lt:j<t) (ht:t≤W.cs.length) :
    paid W t (tip W (Low32.Flat.key W j))=paid W j (tip W (Low32.Flat.key W j))+W.q (Low32.Flat.key W j) := by
  induction t with
  | zero=>omega
  | succ t ih=>
    rw [pay ht]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with low|rfl
    · rw [late d hj low ht,ite_eq_right (by decide)]
      exact ih low (by omega)
    rw [ite_eq_left (d.both (key_mem hj)).1]

theorem depthTip (d:Docket W) (hj:j<W.cs.length) :
    depths W (tip W (Low32.Flat.key W j))=paid W j (tip W (Low32.Flat.key W j))+W.q (Low32.Flat.key W j) := by
  have e:=fixed d hj hj (Nat.le_refl _)
  rw [paid,List.take_length] at e
  exact e

theorem parent (d:Docket W) (ht:t≤W.cs.length) (i:Nat) (r:Nat) :
    (top r W i t=0 ∧ ∀j<t,W.sets (Low32.Flat.key W j) i=false) ∨
    ∃j<t,top r W i t=r+2*j+1 ∧ W.sets (Low32.Flat.key W j) i=true ∧
      paid W t i=depths W (tip W (Low32.Flat.key W j)) := by
  induction t with
  | zero=>exact .inl ⟨rfl,fun _ h=>by omega⟩
  | succ t ih=>
    rw [top,pay ht]
    by_cases on : W.sets (Low32.Flat.key W t) i=true
    · rw [ite_eq_left on,ite_eq_left on]
      exact .inr ⟨t,by omega,rfl,on,by rw [prior d ht on,depthTip d ht]⟩
    rw [ite_eq_right on,ite_eq_right on]
    rcases ih (by omega) with ⟨eq,off⟩|⟨j,hj,e,yes,z⟩
    · refine .inl ⟨eq,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with low|rfl
      · exact off j low
      exact Bool.eq_false_iff.mpr on
    exact .inr ⟨j,by omega,e,yes,z⟩

def chargeBook (W:Books P) (i:Nat):=relPrice W (Gauge.Word.root W i) i

theorem tipShift (d:Docket W) (ht:t<W.cs.length)
    (r:Nat) :
    let i:=tip W (Low32.Flat.key W t)
    (top r W i t=0 ∧ chargeBook W i=0) ∨
    ∃j<t,top r W i t=r+2*j+1 ∧ W.sets (Low32.Flat.key W j) i=true ∧
      chargeBook W i=chargeBook W (tip W (Low32.Flat.key W j)) - W.p (tip W (Low32.Flat.key W j)) - W.p (bud W (Low32.Flat.key W t)) := by
  intro i
  rcases parent d (Nat.le_of_lt ht) i r with ⟨e,off⟩|⟨j,hj,e,on,dep⟩
  · left;refine ⟨e,?_⟩
    have find:(W.cs.find? (fun k=>W.sets k i))=some (Low32.Flat.key W t):=by
      have s:List.find? (fun k=>W.sets k i) (W.cs.take t)=none:=by
        apply List.find?_eq_none.mpr
        intro k mk
        obtain ⟨j,hj,eq⟩:=List.mem_iff_getElem.mp mk
        have lj:j<t:=by rw [List.length_take] at hj;omega
        rw [←eq,List.getElem_take,show W.cs[j]=Low32.Flat.key W j by simp [Low32.Flat.key,List.getElem?_eq_getElem (show j<W.cs.length by omega)],off j lj]
        decide
      rw [←List.take_append_drop (t+1) W.cs,List.take_succ_eq_append_getElem ht,List.find?_append,List.find?_append,s]
      simp [show W.cs[t]=Low32.Flat.key W t by simp [Low32.Flat.key,List.getElem?_eq_getElem ht],
        show W.sets (Low32.Flat.key W t) i=true from (d.both (key_mem ht)).1]
    rw [chargeBook,Gauge.Word.root,find,relPrice]
    change H W i-H W i=0
    grind
  right; refine ⟨j,hj,e,on,?_⟩
  have lt:j<W.cs.length:=by omega
  obtain ⟨a,_,_,eq⟩:=Gauge.Word.common d.shape (key_mem lt)
  rw [chargeBook,chargeBook,eq _ on,eq _ (d.both (key_mem lt)).1]
  have h:depths W i=depths W (tip W (Low32.Flat.key W j))+
      (W.p i+W.p (bud W (Low32.Flat.key W t))):=by
    rw [←dep,(d.both (key_mem ht)).2.2]
    exact depthTip d ht
  unfold relPrice
  change W.p i-depths W i-H W (tip W a)=
    W.p (tip W (Low32.Flat.key W j))-depths W (tip W (Low32.Flat.key W j))-H W (tip W a)-_-_
  grind only


theorem axisShift (d:Docket W) (i r:Nat) :
    (top r W i W.cs.length=0 ∧ ∀j∈W.cs,W.sets j i=false) ∨
    ∃j<W.cs.length,top r W i W.cs.length=r+2*j+1 ∧ W.sets (Low32.Flat.key W j) i=true ∧
      chargeBook W i=chargeBook W (tip W (Low32.Flat.key W j)) + W.p i - W.p (tip W (Low32.Flat.key W j)) := by
  rcases parent d (Nat.le_refl _) i r with ⟨e,off⟩|⟨j,hj,e,on,dep⟩
  · left;refine ⟨e,?_⟩
    intro k mk
    obtain ⟨j,hj,eq⟩:=List.mem_iff_getElem.mp mk
    rw [←eq,show W.cs[j]=Low32.Flat.key W j by simp [Low32.Flat.key,List.getElem?_eq_getElem hj]]
    exact off j hj
  right;refine ⟨j,hj,e,on,?_⟩
  obtain ⟨a,_,_,eq⟩:=Gauge.Word.common d.shape (key_mem hj)
  rw [chargeBook,chargeBook,eq _ on,eq _ (d.both (key_mem hj)).1]
  rw [paid,List.take_length] at dep
  have h:depths W i=depths W (tip W (Low32.Flat.key W j)):=dep
  unfold relPrice
  change W.p i-depths W i-H W (tip W a)=
    W.p (tip W (Low32.Flat.key W j))-depths W (tip W (Low32.Flat.key W j))-H W (tip W a)+_-_
  grind only

#print axioms axisShift
#print axioms tipShift
end WordRAM.Native.Centers
