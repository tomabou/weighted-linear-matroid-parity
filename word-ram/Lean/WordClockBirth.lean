import WordClockBasis

namespace WordRAM.FieldCPU.Repair.Reseat.Cold
open Lean.Grind Native Native.Low32.Seed PortController WordBootWeightSpec
open ParityCode ParityPrice ParityGuard
open PortChart (Job)
open WordSize Native.Birth
open WordRelative WordRelative.Source
open WordClockMin (role hgt o first)
open PortEvent (pairPrice)
open Low32.Salary.Gather (desc)
open ParityPriceDigits (count)
open WordGram
open StencilPort (header)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {J:Job F P} {T:TensorBlocks.Table}
  {y:Ctrl F P} {prog:PortChart.Cmd} {weights:Nat→Int} {b s m w K i j:Nat}
  {H:File b} {V:Store} {M:Nat→Int} {lane:Bool} {sg:Int}



open PortController (span)
open PortPivot SinglePortStart
open WordRAM.Native.Low32.Seed (sign)
open ParityPriceRead (Enc)
open ParityPriceDigits (count)

theorem empty (T:TensorBlocks.Table) (sc:Scalars P) (u:Input F P) (y:Ctrl F P):
    let x:=initialSheet T sc u y
    x.book.cs=[] ∧ (∀k,x.line.mark k=none) ∧ first x=none ∧
    ∀i,(role x i=.plus ∨ role x i=.idle) ∧ (hgt x i=x.book.p i) ∧
      x.line.desk.s.g.block i=i/2 :=by
  intro x; refine ⟨rfl,fun _=>rfl,rfl,fun i=>⟨?_,rfl,rfl⟩⟩
  change (if (residual u (PortLaunch.bid u sc y)).any (fun k=>k/2==i/2) then Role.plus else Role.idle)
    =.plus ∨ _
  change _ ∨ (if (residual u (PortLaunch.bid u sc y)).any (fun k=>k/2==i/2) then Role.plus else Role.idle)
    =.idle
  split <;> simp

theorem signed (fresh:PortWeighted.Started T prog J y)
    (hit:role (initialSheet T J.sc J.u y) i=.plus) :
    let x:=initialSheet T J.sc J.u y
    count J.u≤i/2 ∧ i/2<grand J.u ∧
    Low32.Seed.sign J i=(if i%2=0 then -1 else 1) ∧
    hgt x i-o x=(if i%2=0 then -pairPrice J.x (i/2) else pairPrice J.x (i/2)) :=by
  intro x
  change (PortLaunch.load J.u J.sc y).g.role i=.plus at hit
  rw [PortLaunch.roleRead fresh.fresh.signed] at hit
  obtain ⟨r,lr,member,yes⟩:=PortLaunch.actual J hit
  have root:=launchIndex J.u J.even r
  have hat:= (PortLaunch.index J hit).1
  have bound:i<PortController.span J.u:=by have:=totalColumns J.u J.even;omega
  have side:i∈PortLaunch.B J ↔ i%2=0:=by
    rcases yes with hz|hz
    · rw [hz];apply iff_of_true _ (by omega)
      unfold PortLaunch.B
      rw [target_B J.even J.offer]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
    rw [hz];exact iff_of_false (launch_member J.even J.offer lr).2 (by omega)
  refine ⟨by omega,hat,?_,?_⟩
  · change (if i∈PortLaunch.B J then (-1:Int) else 1)=_
    simp only [side]
  change PortLaunch.read J.u y i - -PortLaunch.signedTime J.u J.sc y =_
  rw [PortLaunch.readExact fresh.fresh.signed bound,PortLaunch.exactTime fresh.fresh.signed]
  have e:=PortLaunch.priceMark J hit
  simp only [side] at e
  exact e

theorem stamp (correct:weightsOK J.u J.sc weights)
    (fresh:PortWeighted.Started T prog J y) (hit:role (initialSheet T J.sc J.u y) i=.plus)
    (lane:Bool):
    let x:=initialSheet T J.sc J.u y
    let sg:Int:=if i%2=0 then -1 else 1
    (mainAxis J.sc).R (firstLeg J.sc x lane i) (entry J.u weights lane sg) ∧
    Tagged J.sc (List.range (grand J.u)) (firstLeg J.sc x lane i) (unitTag lane sg (i/2)):=by
  intro x sg
  obtain ⟨l,r,_,eq⟩:=signed fresh hit
  have main:=Launch.pair correct J.start.start.prices r
  rw [Launch.ext,ite_eq_right (Nat.not_lt_of_ge l)] at main
  have price:(mainAxis J.sc).R (hgt x i-o x) (sg*Launch.launch J.u weights):=by
    rw [eq]
    unfold sg;split
    · rw [Int.neg_mul,Int.one_mul];exact (mainAxis J.sc).neg main
    rw [Int.one_mul];exact main
  rw [twice J.u weights lane] at price
  constructor
  · unfold firstLeg
    cases lane
    · rw [factor,ite_eq_right (by decide),Int.one_mul] at price;exact price
    apply (mainAxis J.sc).half
    rw [ite_eq_left rfl,halves]
    rw [factor,ite_eq_left rfl,show ∀a:Int,2*a=a+a by intro a;omega] at price
    exact price
  have raw:Enc J.sc (hgt x i-o x) (ParityRoute.code (fun l=>sg*unit (i/2) l) (List.range (grand J.u))):=by
    have tag:=pair32 (D:=J) r
    rw [eq]
    unfold sg;split
    · simpa only [Int.neg_mul,Int.one_mul,unit,PortLaunch.mark] using negative tag
    simpa only [Int.one_mul,unit,PortLaunch.mark] using! tag
  unfold Tagged firstLeg
  cases lane
  · have shape:unitTag false sg (i/2)=fun l=>sg*unit (i/2) l+sg*unit (i/2) l:=by
      funext l;change 2*sg*_=_
      ring
    rw [shape,ite_eq_right (by decide)]
    exact joined raw raw
  rw [ite_eq_left rfl,halves]
  exact raw

#print axioms signed
#print axioms stamp
end WordRAM.FieldCPU.Repair.Reseat.Cold

