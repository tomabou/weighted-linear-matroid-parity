import BoardChronicleBids
import BoardChronicleUnary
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


theorem Ready.soloBid (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (fr:x.line.desk.shelf.Fresh (x.line.desk.tag (x.line.desk.indexedFork i j) t d))
    (un:command x.line i j≠.fuse) :
    Priced x.line x.book (x.book.fuse x.line i j t d) D D ∧ Debit a D (x.fuse i j t d) D .edit := by
  have h:=a.state.mounted.st
  have old:x.book.fuse x.line i j t d=x.book:=unpriced un
  have keep:Active u (x.line.fuseAt i j t d) (x.book.fuse x.line i j t d) D label:=by
    rw [old]
    exact ⟨p.hist,fun _ m e=>old ▸ (p.sealed _ m e).fuseAt h hit same fr,p.ready⟩
  have pay:Priced x.line x.book (x.book.fuse x.line i j t d) D D:=by simp [Priced,old]
  obtain ⟨after,basis,_⟩:=a.state.fuseAt hit same fr
  exact ⟨pay,.join hit same fr pay,⟨after,Defended.join h a.state.season hit same fr⟩,
    ⟨label,keep⟩,basis,a.state.joinDebit hit same fr keep.ceiling rfl (Nat.le_refl _)
      (fun ne=>False.elim (ne (congrArg Books.cs old))),
    Nat.le_refl _,rfl,Nat.le_refl _,Nat.le_refl _⟩

#print axioms Ready.soloBid
end Rotor
end RoundState
end PortChart.Exit

