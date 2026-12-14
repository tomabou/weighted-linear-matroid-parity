import PortSeatControl
/-! Reconstruct each pass from the same fixed tape. The card stream is immutable and the role directory is the only changed side structure. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortGauge.Reroll (control controlFloor)
open PortFreshBank (base)

theorem Snapshot.move (q : Snapshot u R x g w routes xs)
    (f : Untouched x y 10 35) (lo : 128≤R) : Snapshot u R y g w routes xs := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i l
    exact (f.same _ (by unfold slot mark;omega)).trans (q.addr i l)
  · intro i l
    exact (f.same _ (by unfold slot mark;omega)).trans (q.name i l)
  · intro i l
    exact (f.same _ (by unfold owner mark;omega)).trans (q.links.prev i l)
  · intro i l
    exact (f.same _ (by unfold owner mark;omega)).trans (q.links.gate i l)
  · intro i l
    exact (f.same _ (by unfold owner mark;omega)).trans (q.links.name i l)
  · intro i l
    exact (f.same _ (by unfold bank;omega)).trans (q.data i l)
  intro i l
  exact (f.same _ (by unfold tagBank mark;omega)).trans (q.empty i l)

theorem baseLow (sp : Space t u x) : base t u≤control t u.n := by
  have := sp.small
  have := sp.legal
  rw [PortGauge.Reroll.controlEq]
  unfold base extent positions queueBase flags archive physical
  omega

theorem Pass.zone (a : Pass t u R x y) (sp : Space t u x) (gap : control t u.n+17≤R) :
    ∀j,j≤16→y.index (control t u.n+j)=x.index (control t u.n+j) := by
  have := baseLow sp
  have := controlFloor t u.n
  intro i l
  exact a.ix _ (by omega) (by unfold outside mark bank;omega) (.inr (by omega))

theorem Pass.late (a : Pass t u R x y) (ar : Arena t u R x) (low : 128≤R) :
    ∀j,R+281*physical u.n≤j→y.index j=x.index j := by
  have := ar.above
  have := PortScanArena.order t u
  intro i m
  exact a.ix _ (by omega) (by unfold outside mark bank;omega) (.inr (by omega))

theorem resume (sc : Scalars P) (h : Rank t u p₀ x g)
    (sp : Space t u x) (ar : Arena t u R x)
    (gap : control t u.n+17≤R) (h₀ : Fits u R w)
    (cards : Faces u.n R x w routes p₀.B w.cs.reverse)
    (finish : p₀.E=p₀.B+7*w.cs.length)
    (a : Pass t u R x y) (q : Snapshot u R y g w routes xs) :
    ∃z,Runs sc u (setup t) y z (551*physical u.n+102) ∧
      Alter u.n R y z ∧ Control u R p₀.B (p₀.B+7*w.cs.reverse.length) z ∧
      Faces u.n R z w routes p₀.B w.cs.reverse ∧ Snapshot u R z g w routes xs := by
  obtain ⟨sp',ar',d⟩:=a.space ar sp
  have read:=a.zone sp gap
  obtain ⟨z,u₁,f,b⟩:=setupRun sc sp' ar' (d.trans h.size)
    ((read 1 (by decide)).trans h.ctrl.stop) ((read 2 (by decide)).trans h.ctrl.old)
  rw [finish] at b
  have keep : Alter u.n R y z := ⟨fun i l _=>f.same i (by omega),f.field,f.val,f.res⟩
  refine ⟨z,u₁,keep,?_,cards.move ((a.alter keep).late ar h₀.room),q.move f h₀.room⟩
  rw [List.length_reverse];exact b
#print axioms Snapshot.move
#print axioms baseLow
#print axioms Pass.zone
#print axioms Pass.late
#print axioms resume

end PortSeat
