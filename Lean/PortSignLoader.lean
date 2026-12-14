import PortSignResident
/-! Recover all pointers from the persistent item block; in particular
old column prices never alias the mutable active-height register. -/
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
open PortGauge.Trim (Decoded unitRun decodeRun decodeFee)
open PortGauge.Reroll (takeWord)

def load (t : Table) :=
  PortGauge.Trim.decode t ;;ₚ takeWord 3 30 ;;ₚ
  block [.mov 40 23,.mov 41 12,.mov 42 30] ;;ₚ hop 40 1 1

def loadFee (n : Nat) := decodeFee n+4+3+(physical n*4+2)

structure Loaded (x : Ctrl F P) (N : Nat) (p : Region) : Prop where
  tune : Tuned x N p.T p.D p.old
  start : x.index 26=p.J
  first : x.index 21=p.B
  rows : x.index 19=p.X
  last : x.index 14=p.Y
  stop : x.index 18=p.E

theorem loadRun (sc : Scalars P) (a : Resident t u b a₀ x)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (load t) x y (loadFee u.n) ∧ Untouched x y 11 42 ∧
      Loaded y (physical u.n) a₀ := by
  obtain ⟨v,p,m,h⟩ := decodeRun sc t u dim a.ctrl
  have lo := controlFloor t u.n
  have old : v.index (control t u.n+15)=a₀.old :=
    (m.same _ (by omega)).trans a.old
  obtain ⟨z,q,r,_,_,j,c⟩ :=
    unitRun sc u 30 12 3 (by decide) h.pointer lo
      (PortGauge.Trim.held a.ctrl (fun _ e _=>m.same _ (by omega))) old
  let w := after sc z [.mov 40 23,.mov 41 12,.mov 42 30]
  have e : Runs sc u (block [.mov 40 23,.mov 41 12,.mov 42 30]) z w 3 := straight sc u z _
  have d : w.index 1=physical u.n :=
    (r.same 1 (by decide)).trans ((m.same 1 (by decide)).trans dim)
  let y := jumped w 40 1 (physical u.n)
  have b : Runs sc u (hop 40 1 1) w y (physical u.n*4+2) := by
    simpa only [d] using! hopRun sc u w 40 1 1 (by decide) (by decide) (by decide)
  have lm := a.place.lower
  have t₀ : z.index 23=a₀.T := (c 23 (by decide) (by decide)).trans h.rows
  refine ⟨y,(p.seq (q.seq (e.seq b))).mono (by unfold loadFee;omega),
    ⟨?_,r.field.trans m.field,r.val.trans m.val,r.res.trans m.res⟩,
    ⟨d,t₀,?_,(c _ (by decide) (by decide)).trans h.signed,j,by omega,a.place.oldPaid⟩,
    (c _ (by decide) (by decide)).trans h.start,(c _ (by decide) (by decide)).trans h.old,
    (c _ (by decide) (by decide)).trans h.labels,(c _ (by decide) (by decide)).trans h.colLabels,
    (c _ (by decide) (by decide)).trans h.stop⟩
  · intro i hi
    simp only [y,w,jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact (r.same i (by omega)).trans (m.same i (by omega))
  change z.index 23+physical u.n*1=_
  rw [t₀,Nat.mul_one]

theorem Loaded.work (ok : h.Contact sc u) (a : Resident t u h.board a₀ x)
    (m : Loaded x (physical u.n) a₀) :
    Work x (physical u.n) a₀.T a₀.D a₀.old a₀.B a₀.J a₀.X
      (h.board.tags h.board.matching) h.board.matching h.board.newGates
      (rack h.board).rows (h.board.old++h.board.new) h.board.zones h.board.p := by
  have ord := a.place.order
  refine ⟨m.tune,m.start,m.first,m.rows,m.last.trans a.place.split,
    m.stop.trans a.place.endAt,?_,a.place.maps,by omega,?_,by omega,
    trimRaw a.raw,gatesFrom a.copies,billsFrom a.due (a.masks ok) (by omega)⟩
  · rw [m.stop,a.place.last]
    simp [Proposal.newGates,ParityConnect.reserved]
  rw [←a.place.endAt]
  exact a.place.paid

#print axioms loadRun
#print axioms Loaded.work

end PortSignInstall
