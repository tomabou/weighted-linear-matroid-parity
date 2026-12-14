import PortArmPatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One marked contraction simultaneously computes the *actual* old
panel mask, redirects every slot, and repairs the predecessor / gate.
All other sender and arena words are preserved outside the dedicated
six-N directory. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Cutout)
open PortFreshBank (Space)
open PortScanArena (Protected)
variable {s : Book P} {c : Cutout}

structure Window (tab : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ j,j<10 ∨ (23<j ∧ j≠27) →
    j<queueBase tab u ∨ queueBase tab u+physical u.n≤j →
    j<mark u.n R ∨ limit (mark u.n R) (physical u.n)≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Window.protected (g : Window tab u R x y) :
    Protected tab u R x y := by
  have b := PortRoster.bounds tab u
  have e : positions tab u=queueBase tab u+2*physical u.n := rfl
  have m := PortScanArena.location u.n R
  refine ⟨?_,fun _ _=>congrFun g.field _,fun _ _ _=>congrFun g.val _,g.res⟩
  intro i lo first second
  exact g.keep _ (by omega) (by omega) (by unfold limit;omega)

theorem Window.trans (a : Window tab u R x y) (b : Window tab u R y z) :
    Window tab u R x z :=
  ⟨fun j k l m=>(b.keep _ k l m).trans (a.keep j k l m),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem Window.arg (h : Window tab u R x y) (ar : Arena tab u R x) (i : Nat) (a : 23<i) (b : i<27) :
    y.index i=x.index i := by
  have := PortRoster.bounds tab u
  have d := h.keep i (by omega) (by omega)
  have := (room ar).2.1
  exact d (by unfold mark;omega)

theorem Changed.links (a : Arena tab u R x) (d : Changed tab u R x y)
    (h : Links (mark u.n R) (physical u.n) x s) :
    Links (mark u.n R) (physical u.n) y s :=
  ⟨fun j m=>(d.head a _ (by unfold slot owner;omega)).trans (h.prev j m),
    fun j m=>(d.head a _ (by unfold slot owner;omega)).trans (h.gate j m),
    fun j m=>(d.head a _ (by unfold slot owner;omega)).trans (h.name j m)⟩

def fold (tab : Table) := table tab ;;ₚ block update

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem foldRun (sc : Scalars P) (h : Space tab u x) (a : Arena tab u R x)
    (dim : x.index 1=physical u.n) (m : Marked (mark u.n R) (physical u.n) x s c)
    (tip : x.index 22=t) (bud : x.index 23=b) :
    ∃ z, Runs sc u (fold tab) x z (fee (physical u.n)+5) ∧ Window tab u R x z ∧
      PortClip.mask tab u (fun i=>decide (i≠t ∧ i≠b ∧ s.g.block i∈c.keys s.g.block)) z ∧
      Directory (mark u.n R) (physical u.n) z (s.fold c t b) := by
  obtain ⟨y,g,d,bits,updated⟩ := paint sc h a dim m.supply
  have lay := (room a).1
  have low := lay.low
  have apart := lay.apart
  have hi := m.root
  have hot : 37≤owner (mark u.n R) (physical u.n) (s.tipKey c) := by unfold owner;omega
  have fixed (i : Nat) (lo : 21<i) (high : i<37) (e : i≠27) :
      y.index i=x.index i := d.keep _ (by omega) (by omega) (by omega)
  have addr := (fixed _ (by decide) (by decide) (by decide)).trans m.leader
  obtain ⟨z,exec,p⟩ := patch sc u addr hot
  have slots : Slots (mark u.n R) (physical u.n) y (s.fold c t b).g.block := by
    refine ⟨foldedBound m t b,?_,fun j l=>(d.odd _ l).trans (m.directory.slots.name j l)⟩
    intro i hi
    rw [updated i hi,tip,bud,m.leader,targetEq]
  have prev := (fixed _ (by decide) (by decide) (by decide)).trans m.previous
  have gate := (fixed _ (by decide) (by decide) (by decide)).trans bud
  refine ⟨z,g.seq exec,⟨?_,p.field.trans d.field,p.val.trans d.val,p.res.trans d.res⟩,?_,
    refresh p (by omega) prev gate (d.links a m.directory.links) slots⟩
  · intro j lo ha hb
    unfold limit at hb
    exact (p.keep _ (by omega) (by unfold owner;omega) (by unfold owner;omega)).trans
      (d.keep _ (by omega) ha (by unfold slot;omega))
  intro i hi
  rw [p.keep _ (by omega) (by unfold owner;omega) (by unfold owner;omega),
    bits i hi,tip,bud]
  exact congrArg Bool.toNat (bitEq s.g.block (c.keys s.g.block) i t b)

#print axioms Window.protected
#print axioms foldRun
end PortArm
