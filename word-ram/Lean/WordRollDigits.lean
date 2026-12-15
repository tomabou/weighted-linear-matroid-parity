import WordRollContact
namespace WordRoll
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (tight)
open WordOrbit.Packed (priorAxis)
variable {ls : List Nat} {f g : Nat→Int} {X Y : Lex P} {L : Nat→Nat→Int}

theorem decode (eq : ParityRoute.code f ls=ParityRoute.code g ls)
    (gap : ∀i∈ls,-31≤f i-g i ∧ f i-g i≤31) : ∀i∈ls,f i=g i := by
  induction ls with
  | nil => simp
  | cons j js ih =>
    rw [ParityRoute.code,ParityRoute.code] at eq
    have a := gap j List.mem_cons_self
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · omega
    exact ih (by omega) (fun k mk=>gap k (List.mem_cons_of_mem _ mk)) _ m

theorem squeeze (a : Tagged sc ls X f) (b : Tagged sc ls X g)
    (gap : ∀i∈ls,-31≤f i-g i ∧ f i-g i≤31) : ∀i∈ls,f i=g i :=
  decode (ParityPriceDigits.inject sc _ _ (a.symm.trans b)) gap

theorem plus (a : Tagged sc ls X f) (b : Tagged sc ls Y g) :
    Tagged sc ls (X+Y) (fun j=>f j+g j) := by
  have t:=joined a b
  rw [show X+X+(Y+Y)=X+Y+(X+Y) by grind] at t
  exact t

structure Raw (sc : Scalars P) (u : Input F P) (H : Harvest F P) (L : Nat→Nat→Int) : Prop where
  tag : ∀i∈H.front.desk.shelf.axes,Tagged sc (List.range (grand u)) (H.ledger.p i) (L i)
  bounded : ∀i∈H.front.desk.shelf.axes,∀l<grand u,(L i l).natAbs≤16

theorem tiny (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (mi : i∈axes x)
    (mj : j<grand u) : (L i j).natAbs≤12 := by
  obtain ⟨f,t,sz⟩:=tight en a mi
  have eq := squeeze (raw.tag i mi) t
    (fun l ml=>by have := raw.bounded i mi l (List.mem_range.mp ml); have:=sz l;omega)
  rw [eq j (List.mem_range.mpr mj)]
  have := sz j; omega

def single (H : Harvest F P) (k l j : Nat) :=
  if j=l then 2*H.shiftDigits (old H k) l else 0

theorem one (a : H.Restart sc u routes) (mk : k<(reserve H.board).cs.length)
    (hit : i∈bits H u k) :
    Tagged sc (List.range (grand u)) (due H i) (single H k i) ∧
    ∀j,(single H k i j).natAbs≤4 := by
  have mi := List.mem_range.mp (List.mem_filter.mp hit).1
  have paid : 2*i∈H.cutReal (old H k) := of_decide_eq_true (List.mem_filter.mp hit).2
  have hl := (List.mem_filter.mp paid).1
  have on := (a.contact.selectedReal.mp hl).1
  have ground : Ground u H.ledger (old H k) i :=
    ⟨on,(a.contact.realZone on).symm.trans (List.mem_filter.mp paid).2⟩
  have rh := (a.contact.closedPairs (back a mk) (PortChartClosedPrice.pairOn a.present.even mi)).mp paid
  have x := shortCodeContact a.contact (back a mk) ground hl (List.mem_filter.mp rh).1
  have value:=joined x x
  have identity : (fun j=>ParityGrowth.digit i (H.shiftDigits (old H k) i) j+
      ParityGrowth.digit i (H.shiftDigits (old H k) i) j) = single H k i := by
    funext j; unfold ParityGrowth.digit single;split <;> omega
  rw [identity] at value
  refine ⟨value,?_⟩
  have := (Reopen.Gauge.Word.shift a.contact (back a mk)).1 i
  intro j;unfold single;split <;>omega

theorem pair (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (mk : k<(reserve x.harvest.board).cs.length)
    (hit : i∈bits x.harvest u k) (mj : j<grand u) :
    L (2*i) j+L (2*i+1) j=single x.harvest k i j := by
  have mi := List.mem_range.mp (List.mem_filter.mp hit).1
  have live (d : Nat) (lt : d<span u) : d∈axes x := by
    have ok:=priorAxis a (i:=d) (by omega)
    rw [onReal a lt] at ok;exact ok
  have sz:=PortController.totalColumns u a.present.even
  have l:=live (2*i) (by omega)
  have r:=live (2*i+1) (by omega)
  obtain ⟨t,b⟩:=one a mk hit
  exact squeeze (plus (raw.tag _ l) (raw.tag _ r)) t (fun h mh=>by
    have := tiny en a raw l (List.mem_range.mp mh)
    have := tiny en a raw r (List.mem_range.mp mh)
    have := b h;omega) j (List.mem_range.mpr mj)

def subtotal (L : Nat→Nat→Int) (js : List Nat) (j : Nat) :=
  (js.map (fun i=>L (2*i) j+L (2*i+1) j)).sum

theorem partialCost (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (mk : k<(reserve x.harvest.board).cs.length)
    (nd : ls.Nodup) (sub : ls⊆bits x.harvest u k) (mj : j<grand u) :
    subtotal L ls j = if j∈ls then 2*x.harvest.shiftDigits (old x.harvest k) j else 0 := by
  induction ls with
  | nil=>simp [subtotal]
  | cons i ls ih=>
    obtain ⟨n,d⟩:=List.nodup_cons.mp nd
    have p:=ih d (fun _ m=>sub (List.mem_cons_of_mem _ m))
    rw [subtotal,List.map_cons,List.sum_cons,pair en a raw mk (sub List.mem_cons_self) mj]
    unfold subtotal at p
    rw [p,single]
    by_cases e:j=i
    · subst j;simp [n]
    simp [e]

theorem allDigits (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (raw : Raw sc u (contactAt c).x.harvest L) (member : e∈(schedule c).rows)
    (mj : j<grand u) :
    let H:=(contactAt c).x.harvest
    subtotal L (tags e.2) j = 2*H.shiftDigits (old H e.1) j ∧
    ∀ls,ls.Sublist (tags e.2) → (subtotal L ls j).natAbs≤4 := by
  obtain ⟨mk,perm,_⟩:=(total re).2.2.2 e member
  have a:=(cycle c).1.restart
  have sz : (after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length := List.length_map _
  rw [sz] at mk
  have nd := perm.nodup_iff.mpr (List.filter_sublist.nodup List.nodup_range)
  have z:=partialCost en a raw mk nd perm.subset mj
  refine ⟨?_,?_⟩
  · rw [z];simp [perm.mem_iff,bits,mj,Harvest.shiftDigits];intro h;rw [ite_eq_right h];rfl
  intro ls h
  rw [partialCost en a raw mk (h.nodup nd) (fun _ mi=>perm.subset (h.subset mi)) mj]
  have := (Reopen.Gauge.Word.shift a.contact (back a mk)).1 j
  split <;>omega

#print axioms allDigits
end WordRoll
