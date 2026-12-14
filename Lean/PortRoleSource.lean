import PortRolePower

/-! The role-to-class conversion only reads words attached to live
labels. Inactive words may contain arbitrary stale data. This holds
for repeated wakes in either direction of the immutable first panel. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Risen AfterWake born risingDesk)
open PortPriorityWitness (Seen)
open PortLaunch.Records (ptr base)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v w orig : Ctrl F P} {t : Table}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {cost : Cmd} {δ : Lex P} {prior : PortRosterBootPC.Ready t cost D orig}
  {i j R : Nat}
open PortRecordStart (original output roles Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortLaunch (orderedR orderedC)
open PortRoster (Encoded Shows)
variable {a : Desk F P} {trees : Trees}

abbrev task (D : Job F P) (a : Desk F P) :=
  a.ordered none (orderedR D) (orderedC D)

structure Plan (t : Table) (D : Job F P) (R : Nat) (a : Desk F P)
    (x : Ctrl F P) : Prop where
  arena : Arena t D.u R x
  space : PortFreshBank.Space t D.u x
  dim : x.index 1=D.N
  sides : Encoded t D.u (original D) x
  layout : (orderedR D ++ orderedC D).Perm a.shelf.axes
  words : Words D.u.n R x a
  payload : Payload x (base t D) R (task D a)

def bits (n R : Nat) (x : Ctrl F P) (i : Nat) := x.index (bank n R+i)

theorem shown (D : Job F P) :
    Shows (4*D.u.n) (original D) false (orderedR D) (orderedC D) := by
  obtain ⟨axis,r,c⟩ := PortLaunch.canonicalAxes D
  have uniq := (r.append c).nodup_iff.mp axis.1
  have apart (i : Nat) (a : i∈(PortPivot.phase2 D.u D.d).B)
      (b : i∈(PortPivot.phase2 D.u D.d).N) : False :=
    (List.nodup_append.mp uniq).2.2 i a i b rfl
  exact (PortRoster.full _ apart).reorder r.symm c.symm

theorem labelBound (D : Job F P) :
    ∀ i∈orderedR D++orderedC D,i<4*D.u.n := by
  intro i m
  obtain ⟨_,a,b⟩ := PortLaunch.canonicalAxes D
  have eq := (a.append b).mem_iff.mp m
  have hi := List.mem_range.mp ((PortLaunch.partition D).mem_iff.mpr eq)
  have := D.m
  unfold PortController.span at hi
  omega

theorem Plan.saved (h : Plan t D R a x) (m : i∈orderedR D++orderedC D) :
    bits D.u.n R x i=PortClass.encode (task D a) i := by
  unfold bits
  rw [h.words _ (h.layout.subset m)]
  change code (a.s.g.role i)=(if a.s.g.role i=.plus then 1 else if a.s.g.role i=.idle then 2 else 0)
  cases a.s.g.role i <;>rfl

theorem Plan.pin (h : Plan t D R a x) (plus row : Bool) :
    PortClass.group (4*D.u.n) (original D) (bits D.u.n R x) plus row=
      labels (task D a) plus row := by
  have s := shown D
  have eq : PortClass.group (4*D.u.n) (original D) (bits D.u.n R x) plus row =
      PortClass.group (4*D.u.n) (original D) (PortClass.encode (task D a)) plus row := by
    unfold PortClass.group
    apply List.filter_congr
    intro i m
    by_cases present : PortClass.side row (original D i)=true
    · have mem : i∈orderedR D++orderedC D := by
        apply List.mem_append.mpr
        cases row with
        | true => exact .inl ((s.rows i (List.mem_range.mp m)).mp present)
        | false => exact .inr ((s.cols i (List.mem_range.mp m)).mp present)
      simp only [PortClass.accept,h.saved mem]
    simp [PortClass.accept,present]
  rw [eq]
  exact PortClass.exactLabels rfl (fun _=>rfl) (PortLaunch.canonicalAxes D).1.1
    (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _)
    (labelBound D) s (fun _ _=>rfl) plus row

theorem Plan.span (h : Plan t D R a x) (wide : 128≤header t) :
    128≤output t D.u ∧ output t D.u+4*(4*D.u.n)≤roles t D.u ∧
    roles t D.u+4*D.u.n≤base t D ∧ base t D+D.N≤R ∧
    extent t D.u+D.N≤R ∧ 128≤R := by
  have l := PortScanArena.below t D.u
  have c := PortScanArena.order t D.u
  have p := h.arena.above
  unfold PortBill.physical at c
  unfold roles output base Job.N
  omega

#print axioms shown
#print axioms labelBound
#print axioms Plan.saved
#print axioms Plan.pin
#print axioms Plan.span

end PortRole
