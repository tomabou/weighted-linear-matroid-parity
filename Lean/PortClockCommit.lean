import PortClockRecover

/-! From a physical winning record to the updated signed endpoint chart.
Both Lex components are read before the loop, so the winner's record
need not be reachable after the update. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}
open StencilPort (header)
open PortRoster (Layout Roster)
open PortRecordStart (classAt roles output)
variable {t : Table} {r : Roster} {s : Nat → Role}

def commit (t : Table) := block halve ;;ₚ recover t ;;ₚ sweep

structure Committed (t : Table) (u : Input F P) (r : Roster)
    (s : Nat → Role) (δ : Lex P) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ i=22 ∨ 37<i → i<roles t u ∨ roles t u+4*u.n≤i →
    y.index i=x.index i
  val : ∀ i,i≠12 → i≠13 → i<pbase t u ∨ pbase t u+2*(4*u.n)≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  pointer : y.index 23=pbase t u
  image : PortClass.Start y (4*u.n) (roles t u) (extent t u) (output t u) r (classAt r)
  amount : price y 12=δ
  adjusted : ∀ i,i<4*u.n → price y (ptr (pbase t u) i)=move (s i) (price x (ptr (pbase t u) i)) δ

theorem commitRun (sc : Scalars P) (s : Nat → Role)
    (h : Layout t u x) (dim : x.index 1=64*u.n)
    (wide : 128≤header t) (safe : 103≤queueBase t u)
    (sides : ∀ j,j<4*u.n → x.index (extent t u+j)=(r j).code)
    (labels : ∀ i,i<4*u.n → classAt r i=code (s i))
    (hi : 16≤cache x) :
    ∃ y,Runs sc u (commit t) x y (3086*u.n+47) ∧ Committed t u r s (delta sc x) x y := by
  let v := after sc x halve
  obtain ⟨amt,keep,vals,field,res⟩ := atHalf sc x hi
  have cv : Layout t u v :=
    ⟨(keep _ (by omega)).trans h.dim,(keep _ (by unfold archive;omega)).trans h.pairs,
      h.small,by rw [show v.index (header t+1)=x.index (header t+1) from keep _ (by omega)];exact h.room⟩
  obtain ⟨a,l,b⟩ := recoverRun sc cv ((keep _ (by decide)).trans dim) safe
    (fun j m=>(keep _ (by unfold extent positions;omega)).trans (sides j m))
  have lo : 103≤pbase t u := by unfold pbase;omega
  have j := b.image
  have hiB := j.layout.roles
  have lowT : 103≤extent t u := Nat.le_trans j.layout.lo (by have := j.layout.sides;omega)
  obtain ⟨y,q,f⟩ := sweepRun sc u s b.ptr j.rolePtr j.width (by omega) (by omega)
    (fun i m=>(j.roles i m).trans (labels i m))
  have paid : price a 12=delta sc x := by
    rw [price,b.val]
    exact amt
  refine ⟨y,((straight sc u x halve).seq (l.seq q)).mono (by change 4+_≤_;omega),
    fun i k e=>(f.keep i (by omega)).trans ((b.keep i k e).trans (keep i (by omega))),
    fun i e d m=>(f.val i m).trans ((congrFun b.val i).trans (vals i e d)),
    f.field.trans (b.field.trans field),f.res.trans (b.res.trans res),
    (f.keep _ (by decide)).trans b.ptr,?_,?_,?_⟩
  · refine ⟨⟨(f.keep _ (by decide)).trans j.width,(f.keep _ (by decide)).trans j.rolePtr,
      (f.keep _ (by decide)).trans j.sidePtr,
      fun i lt=>(f.keep _ (by omega)).trans (j.roles i lt),
      fun i lt=>(f.keep _ (by omega)).trans (j.sides i lt)⟩,j.layout,
      (f.keep _ (by decide)).trans j.output⟩
  · rw [←paid,price,price,f.val _ (by omega),f.val _ (by omega)]
  intro i m
  rw [f.changed i m,paid]
  have l := Nat.le_add_right (pbase t u) (2*i)
  change pbase t u≤ptr (pbase t u) i at l
  have origin : price a (ptr (pbase t u) i)=price x (ptr (pbase t u) i) := by
    rw [price,price,b.val,vals _ (by omega) (by omega),vals _ (by omega) (by omega)]
  rw [origin]

#print axioms commitRun

end PortClockShift
