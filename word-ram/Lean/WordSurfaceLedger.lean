import WordSurface
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

variable {ls : List Slip}

inductive Ledger : {x : Sheet F P} → Ready sc u x → Record →
    Sheet F P → Record → List Bill → List Slip → Prop where
  | nil {x : Sheet F P} {a : Ready sc u x} {D : Record} : Ledger a D x D [] []
  | cons {x : Sheet F P} {a : Ready sc u x} {D : Record}
      {y z : Sheet F P} {E G : Record} {b : Bill} {bs : List Bill} {m : Slip} {ls : List Slip}
      (paid : Debit a D y E b) (act : Actual sc u x y b m)
      (fee : reward D+2*m.hide.length≤reward E)
      (rest : Ledger paid.after E z G bs ls) : Ledger a D z G (b::bs) (m::ls)

theorem Path.ledger (p : Path a D y E bs) : ∃ ls, Ledger a D y E bs ls := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | cons paid _ ih =>
    obtain ⟨ls,rest⟩ := ih
    obtain ⟨m,h,f⟩ := slip paid
    exact ⟨m::ls,.cons paid h f rest⟩

theorem Ledger.lengths (p : Ledger a D y E bs ls) :
    ls.length=bs.length ∧ (ls.map Slip.tick).sum=(bs.map Bill.ticks).sum ∧
    (ls.flatMap Slip.showKeys).length=(bs.map Bill.kids).sum ∧
    reward D+2*(ls.flatMap Slip.hide).length≤reward E := by
  induction p with
  | nil => simp
  | cons _ act fee _ ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    have t := act.1
    have f := act.2.1
    omega

theorem Ledger.path (p : Ledger a D y E bs ls) : Path a D y E bs := by
  induction p with
  | nil => exact .nil
  | cons paid _ _ _ ih => exact .cons paid ih

structure SurfaceBound (g : Nat) (ls : List Slip) : Prop where
  events : ls.length≤32*g
  clocks : (ls.map Slip.tick).sum≤32*g
  hide : (ls.flatMap Slip.hide).length≤6*g
  expose : (ls.flatMap Slip.showKeys).length≤3*g

theorem Ledger.bound (p : Ledger a D y E bs ls) (track : Tracked u x D)
    (busy : 0<x.debt u) : SurfaceBound (grand u) ls := by
  obtain ⟨_,⟨tag,final⟩,_⟩ := p.path.last track
  have limit := final.rewardBound
  have rc := p.path.totals track busy
  have acc := p.path.account
  have fees := p.lengths
  constructor <;> omega

theorem orbit (a : Ready sc u x) (track : Tracked u x D) (busy : 0<x.debt u) :
    ∃ y E bs ls, Driven a D y E bs ∧ Contact y ∧ Ledger a D y E bs ls ∧
      SurfaceBound (grand u) ls := by
  obtain ⟨y,E,bs,p,c⟩ := complete a track busy
  obtain ⟨ls,r⟩ := p.path.ledger
  exact ⟨y,E,bs,ls,p,c,r,r.bound track busy⟩

#print axioms orbit
end WordOrbit
