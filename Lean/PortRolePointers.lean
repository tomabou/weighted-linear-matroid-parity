import PortRoleEligibility

/-! Read the actual free pair and allocator, jump to the directory
and the role bank and preserve the standing fork, including its mouth. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
open PortFreshBank (Stored)
open PortScanArena (mark)
variable {xs : List Nat}

structure Located (n R k : Nat) (x y : Ctrl F P) : Prop where
  tag : y.index 35=mark n R
  role : y.index 36=bank n R
  tip : y.index 22=2*k
  bud : y.index 23=2*k+1
  keep : ∀ i,i<10 ∨ 23<i ∧ i≠35 ∧ i≠36 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def walk := hop 36 1 256 ;;ₚ (block [.mov 35 36] ;;ₚ hop 36 1 24)
def locateBoth (t : Table) := (PortArm.peek t ;;ₚ recover t) ;;ₚ walk

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem walkRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=physical u.n)
    (root : x.index 36=R) (tip : x.index 22=2*k) (bud : x.index 23=2*k+1) :
    ∃ y, Runs sc u walk x y (286*physical u.n+5) ∧ Located u.n R k x y := by
  have one := hopRun sc u x 36 1 256 (by decide) (by decide) (by decide)
  rw [dim] at one
  let v := jumped x 36 256 (physical u.n)
  let w := setI v 35 (v.index 36)
  have save : Runs sc u (block [.mov 35 36]) v w 1 := straight sc u v _
  have two := hopRun sc u w 36 1 24 (by decide) (by decide) (by decide)
  have dim' : w.index 1=physical u.n := dim
  rw [dim'] at two
  let y := jumped w 36 24 (physical u.n)
  refine ⟨y,(one.seq (save.seq two)).mono (by omega),?_,?_,tip,bud,?_,rfl,rfl,rfl⟩
  · change x.index 36+physical u.n*256=mark u.n R
    unfold mark;omega
  · change x.index 36+physical u.n*256+physical u.n*24=bank u.n R
    unfold bank;omega
  intro i away
  simp only [y,w,v,jumped]
  repeat rw [set_ne _ _ (by omega)]

theorem locateBothRun (sc : Scalars P) (sp : Space t u x) (raw : Stored t u x (k::xs))
    (ar : Arena t u R x) (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (locateBoth t) x y (448*physical u.n+71) ∧ Located u.n R k x y := by
  obtain ⟨v,see,m,tip,bud⟩ := PortArm.peekRun sc sp raw
  have nice := (PortArm.stay m t u R).protected
  have lay := (nice.mask ar).space sp ((nice.strong ar.above).2.1.trans sp.dim)
  obtain ⟨w,read,a,r,b⟩ := recoverRun sc lay
  have anchor := r.trans (nice.arena ar).first
  have size := (a.same _ (by decide)).trans ((m.same _ (by decide)).trans dim)
  obtain ⟨y,run,pos⟩ := walkRun sc u size anchor
    ((b _ (by decide) (by decide)).trans tip) ((b _ (by decide) (by decide)).trans bud)
  refine ⟨y,((see.seq read).seq run).mono ?_,pos.tag,pos.role,pos.tip,pos.bud,?_,
    pos.field.trans (a.field.trans m.field),pos.val.trans (a.val.trans m.val),
    pos.res.trans (a.res.trans m.res)⟩
  · unfold PortScanMeta.fee
    omega
  intro i lo
  rw [pos.keep _ lo]
  rcases lo with l|l
  · exact (a.same i (.inl l)).trans (m.same i (.inl l))
  exact (b _ (by omega) (by omega)).trans (m.same _ (by omega))

#print axioms walkRun
#print axioms locateBothRun

end PortRole
