import PortRoleSetup

/-! At every ordinary event the immutable orientation and active role
table suffice to reconstruct the stable sorted-register inputs and
the receiver payload; bounded low scratch is rebuilt from scratch. -/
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

def prepare (t : Table) := armAt t ;;ₚ PortClass.cmd

structure Packed (t : Table) (D : Job F P) (R : Nat) (a : Desk F P) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (37<i ∧ i≠97) → i<output t D.u ∨ roles t D.u≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  src : Sources y D.u.n (task D a)
  first : y.index 27=output t D.u
  last : y.index 30≤roles t D.u
  addr : y.index 23=base t D
  alloc : y.index 97=R

theorem Plan.grouped (h : Plan t D R a x) (wide : 128≤header t) :
    ∃ y, Runs D.sc D.u (prepare t) x y (455*D.N+107) ∧ Packed t D R a x y := by
  obtain ⟨v,k,b⟩ := h.inputAt wide
  obtain ⟨w,c,d⟩ := PortClass.run D.sc D.u b.read
  have hi := h.span wide
  have width : D.N=64*D.u.n := rfl
  have eq := b.alloc
  have ptr := b.addr
  have sr := d.sources D.positive (by omega) b.read.layout.lo (by omega)
    ((b.keep 1 (by decide)).trans h.dim) (by omega) (by omega)
  rw [h.pin,h.pin,h.pin,h.pin] at sr
  refine ⟨w,(k.seq c).mono (by omega),fun i l g=>(d.keep i (by omega) (by omega)).trans (b.keep i l),
    d.val.trans b.val,d.field.trans b.field,d.res.trans b.res,
    ⟨sr.1,sr.2.1,sr.2.2.1,sr.2.2.2,d.order.1,?_⟩,d.start,?_,
    (d.keep _ (by decide) (by omega)).trans ptr,(d.keep _ (by decide) (by omega)).trans eq⟩
  · exact PortRecordStart.sendersEq (R:=orderedR D) (C:=orderedC D)
      rfl (fun _=>rfl) (PortLaunch.canonicalAxes D).1.1
  have upper := d.bound
  have m := d.order
  have r := d.ir.stop
  have v := d.ic.stop
  omega

theorem Packed.items (p : Packed t D R a x y) (h : Plan t D R a x) :
    Payload y (base t D) R (task D a) := by
  refine ⟨h.payload.small,fun i m => ?_⟩
  obtain ⟨lo,_⟩ := h.payload.small i m
  have after : roles t D.u≤ptr (base t D) i := by unfold roles ptr base Job.N;omega
  unfold PortLaunch.Records.Item
  rw [p.keep _ (by omega) (by omega),p.keep _ (by omega) (by omega),p.val]
  exact h.payload.read i m

structure Rebuilt (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (37<i ∧ i<58) ∨ 100≤i → i<output t D.u ∨ roles t D.u≤i →
    i<R ∨ R+24*D.N≤i → y.index i=x.index i
  vals : ∀ i,i<R ∨ R+24*D.N≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Packed.done (b : Packed t D R a x y)
    (c : PortRecordBank.Frame R (R+24*D.N) y z) : Rebuilt t D R x z := by
  refine ⟨?_,?_,c.field.trans b.field,c.result.trans b.res⟩
  · intro i lo mid hi
    apply Eq.trans _ (b.keep i (by omega) mid)
    rcases hi with low|high
    · exact c.keep i (by omega)
    exact c.high i high
  intro i hi
  apply Eq.trans _ (congrFun b.val i)
  exact hi.elim (c.vals i) (c.values i)

#print axioms Plan.grouped
#print axioms Packed.items
#print axioms Packed.done

end PortRole
