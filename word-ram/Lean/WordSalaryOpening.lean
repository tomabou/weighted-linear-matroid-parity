import WordSalarySelected
import WordLowSeedRich
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)




namespace Opening
open SinglePortStart PortPivot
open PortChart (Job)
open Seed (Metadata stamp bid delta edge up down result)
open Seed.Gate.Serial (Retained)
open WordRelative.Source (initialSheet)
variable {J : Job F P} {v₀ : Ctrl F P} {prog : PortChart.Cmd}

def active (J : Job F P) (i : Nat) :=
  Seed.delta J i≠0 ∧ edge J i=0 ∧ i/2≠up J ∧ i/2≠down J
instance (J : Job F P) (i : Nat) : Decidable (active J i) :=by unfold active;infer_instance
def value (J : Job F P) (i k : Nat) := result J i k + if active J i then bid J k else 0

theorem detect (J : Job F P) (i : Nat) :
    active J i ↔ ¬Seed.raw J i ∧ i/2≠up J ∧ i/2≠down J := by
  unfold active Seed.delta edge
  by_cases m : Seed.raw J i
  · rw [ite_eq_left m]
    rw [show Seed.sign J i*(2*Seed.swung J i)=2*(Seed.sign J i*Seed.swung J i) by grind]
    constructor
    · intro l;exact False.elim (l.1 (by have := l.2.1;omega))
    exact fun l=>False.elim (l.1 m)
  rw [ite_eq_right m]
  have e : Seed.sign J i*Seed.swung J i≠0:=by
    unfold Seed.swung;rw [ite_eq_right m]
    unfold Seed.sign
    repeat' first | split | decide
  simp [e,m]

theorem visible (mi : i<span J.u) :
    (PortLaunch.current J).role i=.plus ↔ active J i := by
  rw [detect]
  constructor
  · intro plus
    obtain ⟨k,lk,mem,loc⟩:=PortLaunch.actual J plus
    rw [PortPivot.residual,((distinct J.u).erase _).mem_erase_iff,(distinct J.u).mem_erase_iff] at mem
    have r:=PortController.launchIndex J.u J.even k
    have top:=PortController.launchIndex J.u J.even J.d.top
    have mate:=PortController.launchIndex J.u J.even J.d.mate
    unfold Seed.raw up down
    omega
  rintro ⟨big,skip,skip'⟩
  let k:=i/2-ParityPriceDigits.count J.u
  unfold Seed.raw at big
  unfold up at skip
  unfold down at skip'
  have v:=totalColumns J.u J.even
  unfold grand at v
  have e : i/2=ParityPriceDigits.count J.u+k:=by unfold k;omega
  have r:=PortController.launchIndex J.u J.even k
  have top:=PortController.launchIndex J.u J.even J.d.top
  have mate:=PortController.launchIndex J.u J.even J.d.mate
  refine (source_exact J.even i).mpr ⟨k,?_,by omega⟩
  rw [PortPivot.residual,((distinct J.u).erase _).mem_erase_iff,(distinct J.u).mem_erase_iff]
  exact ⟨by omega,by omega,root_mem (by omega)⟩

theorem role (a : PortWeighted.Started T prog J v₀) (mi : i<span J.u) :
    WordOrbit.raw (initialSheet T J.sc J.u v₀).line i=
      if active J i then .plus else .idle := by
  change (PortLaunch.load J.u J.sc v₀).g.role i=_
  rw [PortLaunch.roleRead a.fresh.signed]
  simp only [←visible mi]
  unfold PortLaunch.current cutFreeSearch
  simp only;split <;>rfl

theorem narrow (J : Job F P) (i k : Nat) : -10≤value J i k ∧ value J i k≤10 := by
  have e:=Seed.resultSmall J i k
  have s : -2≤bid J k ∧ bid J k≤2:=by unfold Seed.bid Seed.unit;repeat' first | split | omega
  unfold value;split <;>omega

theorem zero (mi : i<span J.u) (m : grand J.u≤k) : value J i k=0 := by
  have a:=J.offer.line
  have b:=J.offer.row
  have c:=J.offer.col
  unfold grand at m
  rw [value,Seed.clearEnd mi k m]
  unfold Seed.bid Seed.unit up down
  repeat' first | split | omega

theorem tagged (a : PortWeighted.Started T prog J v₀) (mi : i<span J.u) :
    Tagged J.sc (List.range (grand J.u))
      (saved (initialSheet T J.sc J.u v₀) i) (value J i) := by
  have v:=a.fresh.signed
  unfold saved cent
  rw [role a mi]
  change Tagged _ _ (move _ (PortLaunch.read J.u v₀ i) (-PortLaunch.signedTime J.u J.sc v₀)) _
  rw [PortLaunch.readExact v mi,PortLaunch.exactTime v]
  by_cases yes : active J i
  · rw [ite_eq_left yes,ParityGuard.move,show ∀a b : ParityPrice.Lex P,a- -b=a+b from by intros;grind only]
    have eq : value J i=fun k=>result J i k+bid J k:=by funext k;rw [value,ite_eq_left yes]
    rw [eq]
    exact Seed.addTag (Seed.atResult mi) (Seed.bid_tag J)
  rw [ite_eq_right yes,ParityGuard.move]
  have eq : value J i=result J i:=by funext k;rw [value,ite_eq_right yes,Int.add_zero]
  rw [eq];exact Seed.atResult mi

theorem shadow (a : PortWeighted.Started T prog J v₀) (mi : i<span J.u) :
    Shadow J.sc (grand J.u) (saved (initialSheet T J.sc J.u v₀) i) (value J i) := by
  have c:=Word.lowCode (grand J.u) (value J i)
  have eq : Word.pad (grand J.u) (value J i)=value J i := by
    funext k
    unfold Word.pad
    split
    · rfl
    exact (zero mi (by omega)).symm
  rw [eq] at c
  exact ⟨_,tagged a mi,c⟩

#print axioms role
#print axioms shadow

end Opening
end Salary
end WordRAM.Native.Low32

