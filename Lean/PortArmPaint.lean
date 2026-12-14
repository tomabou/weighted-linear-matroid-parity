import PortArmAddress
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Scratch is confined to the caller's mark and queue bands. This
stronger frame saves the tree payload and *all* sender state outside
the owner-pointer words. In particular raw labels survive the pass. -/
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

open PortFreshBank (Space top)
open PortScanArena (Protected)

def table (tab : Table) := address tab ;;ₚ sweep
def fee (N : Nat) := 443*N+67

structure Changed (tab : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ j, j<10 ∨ (21<j ∧ j≠27) →
    j<queueBase tab u ∨ queueBase tab u+physical u.n≤j →
    j<mark u.n R ∨ slot (mark u.n R) (physical u.n)≤j → y.index j=x.index j
  odd : ∀ j,j<physical u.n→y.index (slot (mark u.n R) j+1)=x.index (slot (mark u.n R) j+1)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Changed.protected (g : Changed tab u R x y) :
    Protected tab u R x y := by
  have b := PortRoster.bounds tab u
  have e : positions tab u=queueBase tab u+2*physical u.n := rfl
  have m := PortScanArena.location u.n R
  refine ⟨?_,fun _ _=>congrFun g.field _,fun _ _ _=>congrFun g.val _,g.res⟩
  intro i lo first second
  exact g.keep _ (by omega) (by omega) (by unfold slot;omega)

theorem Changed.head (a : Arena tab u R x) (g : Changed tab u R x y)
    (j : Nat) (lo : slot (mark u.n R) (physical u.n)≤j) : y.index j=x.index j := by
  have h := (room a).1
  have e := h.apart
  have l := h.low
  exact g.keep _ (by unfold slot at lo;omega) (by unfold slot at lo;omega) (.inr lo)

theorem Quiet.supply (q : Quiet x y) (lay : Range A T N) (s : Supply x T N f g) :
    Supply y T N f g := by
  have := lay.apart
  have := lay.low
  refine ⟨fun i m=>(q.keep _ (by unfold slot;omega)).trans (s.ptr _ m),s.high,?_⟩
  intro i m
  have g := s.high _ m
  exact (q.keep _ (by unfold slot at g;omega)).trans (s.bits i m)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem paint (sc : Scalars P) (h : Space tab u x) (a : Arena tab u R x)
    (dim : x.index 1=physical u.n)
    (data : Supply x (mark u.n R) (physical u.n) f g) :
    ∃ y, Runs sc u (table tab) x y (fee (physical u.n)) ∧ Changed tab u R x y ∧
      PortClip.mask tab u (fun i=>flag i (x.index 22) (x.index 23) (g i)) y ∧
      ∀ i,i<physical u.n→y.index (slot (mark u.n R) i)=
        target i (x.index 22) (x.index 23) (x.index 26) (f i) (g i) := by
  obtain ⟨w,e,z,p⟩ := addressRun sc h a dim
  have lay := (room a).1
  obtain ⟨y,wg,d⟩ := run sc u lay (z.supply lay data) p
  have f₁ := d.frame
  refine ⟨y,(e.seq wg).mono (by unfold fee;omega),
    ⟨fun i l u w=>(f₁.keep _ (by omega) u w).trans (z.keep i l),?_,
      f₁.field.trans z.field,f₁.val.trans z.val,f₁.res.trans z.res⟩,d.masks,d.owners⟩
  intro j hj
  have := lay.low
  have := lay.apart
  exact (f₁.odd j hj).trans (z.keep _ (by unfold slot;omega))

#print axioms Changed.protected
#print axioms Changed.head
#print axioms paint
end PortArm
