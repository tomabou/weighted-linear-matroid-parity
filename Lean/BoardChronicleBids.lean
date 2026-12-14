import BoardChronicleChildren
import PortChartRoundEvent
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}

namespace RoundState
namespace Rotor
variable {x y z₁:Sheet F P}
variable (a:Ready sc u x) (p:Active u x.line x.book D label)
include a p

theorem Ready.bid (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (fr:x.line.desk.shelf.Fresh (x.line.desk.tag (x.line.desk.indexedFork i j) t d)) :
    ∃E,Priced x.line x.book (x.book.fuse x.line i j t d) D E ∧ Debit a D (x.fuse i j t d) E .edit := by
  obtain ⟨E,tag,act,level,ret,more,change,size,pay⟩:=p.fuseAtPriced a.state hit same fr
  obtain ⟨after,basis,_⟩:=a.state.fuseAt hit same fr
  exact ⟨E,pay,.join hit same fr pay,⟨after,Defended.join a.state.mounted.st a.state.season hit same fr⟩,
    ⟨tag,act⟩,basis,a.state.joinDebit hit same fr act.ceiling level more change,
    Nat.le_of_eq level,ret,more,by dsimp [Bill.edit];omega⟩

theorem Ready.releasedAll (closed:Closed x.line.desk.s.g x.line.desk.shelf.M)
    (same:l.desk=x.pre.line.desk) (names:q.result.spent=true→l.FreePair t d)
    (evt:Trigger (a.before closed).state δ)
    (cap:x.pre.cap=some (δ+δ)) (old:Release (a.before closed).state l δ t d k q) :
    ∃E, AllChildren x.book k D E ∧ Finished sc u q (forgetKey (x.book.tick x.pre.line.desk x.pre.line.mark δ) k) t d D E ∧ Debit a D (a.spent closed l δ t q) E (.expire x q) := by
  obtain ⟨trail,clean,_,_,act,_,_,basis,eq⟩:=a.state.preparation p a.shield closed
  obtain ⟨E,tag,post,level,ret,more,size,all,pay⟩:=act.expiredFully old evt same names
  refine ⟨E,all,pay,.release closed trail clean same names evt cap old pay,
    ⟨old.state,old.defended⟩,⟨tag,post⟩,old.sameBasis.trans basis,?_,level,ret,
    Nat.le_of_eq more.symm,?_⟩
  · exact Nat.lt_of_lt_of_eq (old.debit evt same names level (by omega)) eq
  · dsimp [Bill.expire];omega

#print axioms Ready.bid
#print axioms Ready.releasedAll
end Rotor
end RoundState
end PortChart.Exit
