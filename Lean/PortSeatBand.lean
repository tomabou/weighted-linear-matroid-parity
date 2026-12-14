import PortSeatPlain
/-! Protected low controls, card yard, and installed price banks during designation of idle route units. -/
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
open PortFreshBank (base top)

def outside (n R j : Nat) :=
  (j<mark n R ∨ mark n R+9*physical n≤j) ∧
  (j<bank n R ∨ bank n R+physical n≤j)

structure Alter (n R : Nat) (x y : Ctrl F P) : Prop where
  ix : ∀j,j<10 ∨ 48<j → outside n R j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Alter.refl (n R : Nat) (x : Ctrl F P) : Alter n R x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Alter.trans (a : Alter n R x y) (b : Alter n R y z) : Alter n R x z :=
  ⟨fun _ j k=>(b.ix _ j k).trans (a.ix _ j k),b.field.trans a.field,b.val.trans a.val,
    b.res.trans a.res⟩

theorem Alter.early (a : Alter n R x y) (f : j<10 ∨ 48<j) (l : j<mark n R) :
    y.index j=x.index j :=
  a.ix j f ⟨.inl l,.inl (by unfold mark at l;unfold bank;omega)⟩

theorem Alter.late (a : Alter n R x y) (lo : 49≤j) (late : R+281*physical n≤j) :
    y.index j=x.index j :=
  a.ix j (by omega) (by unfold outside mark bank;omega)

structure Pass (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  ix : ∀j,j<10 ∨ 48<j → outside u.n R j →
    j<extent t u ∨ base t u≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Pass.alter (a : Pass t u R x y) (b : Alter u.n R y z) : Pass t u R x z :=
  ⟨fun _ j k l=>(b.ix _ j k).trans (a.ix _ j k l),b.field.trans a.field,b.val.trans a.val,
    b.res.trans a.res⟩

theorem Pass.space (a : Pass t u R x y) (ar : Arena t u R x) (sp : Space t u x) :
    Space t u y ∧ Arena t u R y ∧ y.index 1=x.index 1 := by
  have h₀ := ar.above
  have h₁ := PortScanArena.order t u
  have h₂ := PortFreshBank.before t u
  have low (j : Nat) (l : j<10 ∨ 48<j) (k : j<extent t u ∨ base t u≤j) (p : j<R) :=
    a.ix j l (by unfold outside mark bank;omega) k
  have stamp := low (header t+1) (by omega) (by omega) (by omega)
  exact ⟨⟨⟨(low _ (by omega) (by omega) (by omega)).trans sp.dim,
      (low _ (by omega) (by omega) (by omega)).trans sp.pairs,
      sp.small,by rw [stamp];exact sp.room⟩,
      (low _ (by omega) (by omega) (by omega)).trans sp.rank,by rw [stamp];exact sp.high,
      sp.even,sp.legal⟩,
    ⟨ar.above,by rw [stamp];exact ar.safe,
      (low _ (by omega) (by omega) (by omega)).trans ar.first,
      (low _ (by omega) (by omega) (by omega)).trans ar.last⟩,
    low _ (by omega) (by omega) (by omega)⟩

theorem Alter.encoded (a : Alter u.n R x y) (ar : Arena t u R x)
    {rs : Roster} (e : Encoded t u rs x) : Encoded t u rs y := by
  intro j l
  change j<physical u.n at l
  have h₀ := ar.above
  have h₁ := PortScanArena.order t u
  have h₂ := PortFreshBank.before t u
  exact (a.early (j:=extent t u+j) (by omega) (by unfold mark;omega)).trans (e _ l)

theorem Pass.prices (a : Pass t u R x y) (p : PortRefresh.Prices t u x f.desk) :
    PortRefresh.Prices t u y f.desk := by
  intro i hi;rw [PortDeadlineMerge.key,a.val];exact p i hi

#print axioms Alter.refl
#print axioms Alter.trans
#print axioms Alter.early
#print axioms Alter.late
#print axioms Pass.alter
#print axioms Pass.space
#print axioms Alter.encoded
#print axioms Pass.prices

end PortSeat
