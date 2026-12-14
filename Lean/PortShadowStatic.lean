import PortShadowFreshRoute
import PortShadowCircuit
import PortStripsLayout

/-! The two newborn values are the signed gate price and its negation.
All prior signed values and the persistent ordering strips are untouched. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}
open PortClip (Encounter Offered site)
open ForestLine.Executable (Book Cutout Shelf)
open PortRefresh (Freshened keepOffer)
variable {ys : List Nat} {c : Cutout}

def Static (n R : Nat) (x y : Ctrl F P) : Prop :=
  ∀i,R≤i→i<R+256*physical n ∨ R+268*physical n≤i ∧ i<R+280*physical n→y.index i=x.index i

theorem Static.trans (e : Static n R x y) (j : Static n R y z) : Static n R x z :=
  fun i l b=>(j i l b).trans (e i l b)

theorem Static.preserved (e : Static n R x y) : PortStrips.Preserved n R x y := by
  intro i lo hi
  unfold PortStrips.base at lo
  unfold PortStrips.output at hi
  exact e i (by omega) (by omega)

theorem folderP (w : Books P) (a : Desk F P) (c : Cutout) (k i : Nat) :
    (w.folder a c (2*k) (2*k+1)).p i=
      (if i=2*k then -a.s.g.h (a.s.mouth c) else
         if i=2*k+1 then a.s.g.h (a.s.mouth c) else w.p i) := by
  unfold Books.folder
  split <;>rfl

theorem SignedAt.clip (old : Signed u.n R x a w) (p : Prices t u x a)
    (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1))) (gate : a.s.mouth c∈a.shelf.axes)
    (edit : Freshened x y (ptr (queueBase t u) (a.s.mouth c)) (ptr (base u.n R) (2*k))) :
    Signed u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  intro i mi
  rw [folderP]
  rcases PortRole.entered mi with e|e|im
  · subst i
    rw [edit.tip,p _ gate,ite_eq_left rfl]
  · subst i
    rw [show ptr (base u.n R) (2*k+1)=ptr (base u.n R) (2*k)+2 by unfold ptr;omega,
      edit.bud,p _ gate,ite_eq_right (show 2*k+1≠2*k by omega),ite_eq_left rfl]
  have free : i≠2*k ∧ i≠2*k+1 := Shelf.freed fresh im
  rw [ite_eq_right free.1,ite_eq_right free.2,←old _ im]
  unfold key
  rw [edit.vals _ (by unfold ptr;omega),edit.vals _ (by unfold ptr;omega)]

#print axioms Static.trans
#print axioms Static.preserved
#print axioms folderP
#print axioms SignedAt.clip

end PortShadow
