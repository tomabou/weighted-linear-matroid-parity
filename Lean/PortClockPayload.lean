import PortClockCommit

/-! Extensional readback of the whole shifted chart. This proof is
independent of whether a currently resident role is plus, idle or minus. -/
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
open PortRecordStart (roles Payload)
open PortScanArena (Protected Arena Masked)
open FiveScan (Task)
variable {t : Table} {r : Roster} {s : Nat → Role} {R : Nat}
    {a : Task Nat Nat (Lex P) F}

def shifted (a : Task Nat Nat (Lex P) F) (δ : Lex P) : Task Nat Nat (Lex P) F :=
  { a with g:=ParityGuard.advance a.g δ }

theorem Committed.payload (h : Committed t u r a.g.role δ x y)
    (before : Payload x (pbase t u) R a) (size : ∀ i∈a.xs,i<4*u.n) :
    Payload y (pbase t u) R (shifted a δ) := by
  refine ⟨before.small,?_⟩
  intro j m
  have z := before.read j m
  have b := (before.small j m).1
  have high : roles t u+4*u.n≤ptr (pbase t u) j := by unfold roles ptr pbase;omega
  refine ⟨(h.keep _ (by omega) (by omega)).trans z.1,
    (h.keep _ (by omega) (by omega)).trans z.2.1,?_⟩
  change price y (ptr (pbase t u) j)=move (a.g.role j) (a.g.h j) δ
  exact (h.adjusted _ (size j m)).trans (congrArg (fun i=>move _ i δ) z.2.2)

theorem Committed.shield (h : Committed t u r s δ x y)
    (wide : 128≤header t) (R : Nat) :
    Protected t u R x {y with value:=x.value} := by
  refine ⟨?_,fun i _=>congrFun h.field i,fun _ _ _=>rfl,h.res⟩
  intro i keep out _
  exact h.keep _ (by omega) (by unfold roles;unfold positions at out;omega)

theorem Committed.mask (h : Committed t u r s δ x y)
    (wide : 128≤header t) (ar : Arena t u R x) : Masked t u x y := by
  have q := (h.shield wide R).mask ar
  exact ⟨q.alloc,q.keep,q.res⟩

theorem Committed.arena (h : Committed t u r s δ x y)
    (wide : 128≤header t) (ar : Arena t u R x) : Arena t u R y := by
  have q := (h.shield wide R).arena ar
  exact ⟨q.above,q.safe,q.first,q.last⟩

theorem Committed.signed {D : Job F P} (h : Committed t D.u r s δ x y)
    (base : Signed D x) : Signed D y := by
  have k := PortLaunch.Records.apart t D
  have width : D.N=64*D.u.n := rfl
  intro i m
  rw [h.val _ (by unfold Job.bank;omega) (by unfold Job.bank;omega)
    (.inl (by unfold Job.bank pbase;omega)),h.val _ (by unfold Job.bank;omega)
    (by unfold Job.bank;omega) (.inl (by unfold Job.bank pbase;omega))]
  exact base _ m

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem wonAt {i : Nat×Nat} (won : (FiveScan.run a).winner=some i) :
    (FiveScan.run a).time=some (FiveScan.due a i) := by
  rw [(FiveScan.verified a).1] at won ⊢
  rcases (FiveScan.receipt a (FiveScan.order a)).2 with h|⟨j,_,_,_,g,d⟩
  · rw [h.2.1] at won;contradiction
  rw [won] at g
  cases g
  exact d

#print axioms Committed.payload
#print axioms Committed.shield
#print axioms Committed.mask
#print axioms Committed.arena
#print axioms Committed.signed
#print axioms wonAt

end PortClockShift
