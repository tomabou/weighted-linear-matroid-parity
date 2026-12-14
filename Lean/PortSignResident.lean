import PortSignFresh
import PortChartGaugeTrimMove
import PortChartGaugeDecode
/-! A narrow frame re-establishes the resident descriptor, every pointed
mask, the original charge values, and the caller's column bank. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}
open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest reserve rack rackRows rackCols rackAxes)
open PortChart.Exit.Reopen.Gauge (feesContact)
open ParityBud (sep)
open ParityPivotDual (col)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {b : Proposal F (Lex P)}
open PortGauge.Trim (Region Resident charges stripes)
open PortGauge.Reroll (control controlFloor controlEq)
open PortGauge.Form (Raw)
open StencilPort (header)
variable {a₀ : Region}

structure Frame (x y : Ctrl F P) (T D N : Nat) : Prop where
  ix : ∀i,i<10 ∨ 49≤i → i<T ∨ T+2*N≤i → y.index i=x.index i
  val : ∀i,i<D ∨ D+2*N≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Frame.paid (m : Frame x y T D N) (c : charges x f B ks)
    (hi : B+7*ks.length≤D) : charges y f B ks := by
  induction ks generalizing B with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at hi
    exact ⟨by rw [value,m.val B (by omega),m.val (B+1) (by omega)];exact c.1,
      ih c.2 (by omega)⟩

theorem Frame.resident (m : Frame x y a₀.T a₀.D (physical u.n))
    (a : Resident t u b a₀ x) : Resident t u b a₀ y := by
  have c := controlFloor t u.n
  have l := a.place.lower
  have e := StencilPivotWindow.ceiling t
  have eq := controlEq t u.n
  refine a.move (fun i r _ o=>m.ix i (by omega) o) ?_ (m.paid a.due ?_)
  · rw [m.ix _ (by omega) (by omega)];exact a.room
  rw [←a.place.endAt];exact a.place.paid

theorem Frame.ofChange (m : Change x y T D N) : Frame x y T D N :=
  ⟨fun i h=>m.ix i (by omega),m.val,m.field,m.res⟩

theorem Frame.trans (a : Frame x y T D N) (b : Frame y z T D N) :
    Frame x z T D N :=
  ⟨fun i l h=>(b.ix i l h).trans (a.ix i l h),fun i e=>(b.val i e).trans (a.val i e),
    b.field.trans a.field,b.res.trans a.res⟩

theorem billsFrom {sets : Nat→Nat→Bool} (fees : charges x f B ks)
    (masks : stripes x N sets B R ks) (lo : T+2*N≤R) : Bills x T N sets f B ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih =>
    exact ⟨fees.1,by rw [masks.1];exact lo,fun i h=>by rw [masks.1];exact masks.2.1 _ h,
      ih fees.2 masks.2.2 (by omega)⟩

theorem gatesFrom (c : PortTwin.cards N M A x a m₀ J es) :
    Gates x N a m₀ J es := by
  induction es generalizing J with
  | nil => trivial
  | cons p ps ih =>
    have e := c.1
    exact ⟨⟨e.tip,e.bud,e.mode,e.origin,e.image,e.toCol,e.toRow,e.fromRow,e.fromCol⟩,ih c.2⟩

theorem trimRaw (a : Raw x X (xs++ys)) : Raw x X xs := by
  induction xs generalizing X with
  | nil => trivial
  | cons _ _ ih => exact ⟨a.1,ih a.2⟩

#print axioms Frame.paid
#print axioms Frame.resident
#print axioms Frame.ofChange
#print axioms Frame.trans
#print axioms billsFrom
#print axioms gatesFrom
#print axioms trimRaw

end PortSignInstall
