import PortRoleClass

/-! Regenerate four exact physical banks after any ordinary shift
or growth without an external sorted-input, scratch-address, or
class oracle. All fields and the permanent role and owner memory
survive. -/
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
open PortScanArena (Stays)
def rebuild (t : Table) := prepare t ;;ₚ PortRecordBank.batch

theorem Rebuilt.protect (f : Rebuilt t D R x y) (wide : 128≤header t) :
    Protected t D.u R x y := by
  refine ⟨?_,fun i _=>congrFun f.field i,fun _ _ a=>f.vals _ (.inl a),f.res⟩
  intro i a b c
  have := PortScanArena.order t D.u
  have fee := PortScanArena.band D.u.n R
  have off : positions t D.u=queueBase t D.u+128*D.u.n := by
    have e := (PortScanArena.order t D.u).2.2.2.1
    unfold physical at e
    omega
  apply f.keep i (by omega) (by unfold output roles;omega)
  unfold physical at fee
  unfold Job.N;omega

theorem Rebuilt.high (f : Rebuilt t D R x y) (wide : 128≤header t) (ar : Arena t D.u R x)
    (i : Nat) (up : R+24*D.N≤i) : y.index i=x.index i := by
  have bounds := PortRole.space ar wide
  have d : roles t D.u≤extent t D.u := by unfold roles extent positions;omega
  exact f.keep i (by omega) (by omega) (.inr up)

theorem Rebuilt.stays (f : Rebuilt t D R x y) (wide : 128≤header t) (ar : Arena t D.u R x) :
    Stays D.u.n R x y :=
  fun i l _ => f.high wide ar i (by unfold mark physical at l;unfold Job.N;omega)

theorem Rebuilt.pair (f : Rebuilt t D R x y) (wide : 128≤header t) (ar : Arena t D.u R x) :
    PortClockShift.pair y=PortClockShift.pair x := by
  have loc := PortScanArena.below t D.u
  have hi := PortScanArena.order t D.u
  have cap := ar.above
  unfold PortClockShift.pair
  rw [f.keep _ (by decide) (by unfold output;omega) (by omega),
      f.keep _ (by decide) (by unfold output;omega) (by omega)]

theorem Plan.rebuildRun (h : Plan t D R a x) (wide : 128≤header t) :
    ∃ y trees, Runs D.sc D.u (rebuild t) x y (20*D.N*packet t D.u.n) ∧
      Rebuilt t D R x y ∧ Banks y D.u.n R (base t D) (task D a) trees ∧
      y.index 27=output t D.u ∧ y.index 30≤roles t D.u := by
  obtain ⟨w,c,d⟩ := h.grouped wide
  have info := d.items h
  obtain ⟨z,trees,r,f,k,l⟩ :=
    PortRecordBank.batchFor (sc:=D.sc) (u:=D.u) t (task D a)
      d.src.pr d.src.pc d.src.ir d.src.ic
      (by rw [d.addr];exact info.block) (by rw [d.addr];exact info.height)
  have issued := d.src.issued f.toFixed
  rw [d.alloc] at issued f k l
  rw [d.addr] at l
  refine ⟨z,trees,(c.seq r).mono ?_,d.done f,
    ⟨(f.keep _ (.inl (by decide))).trans d.addr,k,issued,info.next f.toFixed,l⟩,
    (f.keep _ (.inl (by decide))).trans d.first,?_⟩
  · have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
    have many : 64≤D.N := by unfold Job.N;have := D.positive;omega
    change 455*D.N+107+12*D.N*packet t D.u.n≤_
    rw [Nat.mul_assoc 12,Nat.mul_assoc 20]
    omega
  rw [f.keep _ (.inl (by decide))]
  exact d.last

theorem Plan.after (h : Plan t D R a x) (wide : 128≤header t)
    (f : Rebuilt t D R x y) (b : Banks y D.u.n R (base t D) (task D a) trees) :
    Plan t D R a y := by
  have ar := h.arena
  have m := f.protect wide
  have j := m.mask ar
  have room := h.span wide
  have keep : ∀ i∈a.shelf.axes, i<physical D.u.n := by
    intro i hi
    have := labelBound D i (h.layout.symm.subset hi)
    unfold physical;omega
  have limits : extent t D.u≤R := by omega
  have dim : y.index 1=D.N :=
    (f.keep 1 (by decide) (by omega) (by omega)).trans h.dim
  refine ⟨m.arena ar,?_,dim,?_,h.layout,h.words.copy (.ofStays (f.stays wide ar)) keep,b.words⟩
  · exact j.space h.space ((m.strong ar.above).2.1.trans h.space.dim)
  intro i l
  have d : roles t D.u≤extent t D.u := by unfold roles extent positions;omega
  have up := (PortRole.space ar wide).1
  exact (f.keep _ (by omega) (by omega) (by unfold Job.N at room;omega)).trans (h.sides i l)

#print axioms Rebuilt.protect
#print axioms Rebuilt.high
#print axioms Rebuilt.stays
#print axioms Rebuilt.pair
#print axioms Plan.rebuildRun
#print axioms Plan.after

end PortRole
