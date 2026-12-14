import PortAtlasStore
/-! The vault is on retired index cells in the original materialization.
The presently active descriptors are entirely outside. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortScanArena (Masked below band)
open PortRole (Plan bank)
open PortLaunch.Records (ptr Item)
variable {a : Desk F P} {s : FiveStore.Store F}

abbrev Preserved (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Copied x y (mark u.n R) (vault t u) (spanShadow u)
abbrev Recalled (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Copied x y (vault t u) (mark u.n R) (spanShadow u)

theorem Copied.early (e : Preserved t u R x y) (wide : 128≤header t)
    (small : i<7 ∨ i=9 ∨ (header t≤i ∧ i<vault t u)) : y.index i=x.index i := by
  have := below t u
  unfold vault at *
  exact e.keep i (by omega) (by unfold vault;omega)

theorem Copied.mask (e : Preserved t u R x y) (wide : 128≤header t) :
    Masked t u x y := by
  have := below t u
  refine ⟨Nat.le_of_eq (e.early wide (by unfold vault; omega)).symm,?_,e.res⟩
  exact fun i l b _=>e.early wide (by unfold vault;omega)

theorem Copied.arena (e : Preserved t u R x y) (wide : 128≤header t)
    (a : Arena t u R x) : Arena t u R y := by
  have := below t u
  refine ⟨a.above,?_,?_,?_⟩
  · rw [e.early wide (by unfold vault;omega)];exact a.safe
  · rw [e.early wide (by unfold vault;omega)];exact a.first
  · rw [e.early wide (by unfold vault;omega)];exact a.last

theorem Copied.buffer (e : Preserved t u R x y) (wide : 128≤header t)
    (a : Arena t u R x) (room : vault t u+spanShadow u≤R)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)) :
    Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y) := by
  apply StencilPivotWindow.keep b
  · intro i l
    have := below t u
    have bc := band u.n R
    have good := a.safe
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<PortScanArena.key t u.n) ∨ x.index (header t+1)≤i at l
    unfold vault at *
    exact e.keep i (by omega) (by unfold vault;omega)
  exact fun _ _=>congrFun e.field _

theorem Copied.space (e : Preserved t u R x y) (wide : 128≤header t)
    (s : Space t u x) : Space t u y := by
  have := below t u
  exact (e.mask wide).space s ((e.early wide (by unfold vault;omega)).trans s.dim)

theorem Copied.signed (e : Preserved t D.u R x y) (s : Signed D x) : Signed D y := by
  intro i m
  rw [e.val]
  exact s i m

theorem Copied.plan (e : Preserved t D.u R x y) (wide : 128≤header t)
    (room : vault t D.u+spanShadow D.u≤R) (m : Plan t D R a x) : Plan t D R a y := by
  have lo := below t D.u
  have ord := PortScanArena.order t D.u
  refine ⟨e.arena wide m.arena,e.space wide m.space,(e.early wide (.inl (by decide))).trans m.dim,
    (e.mask wide).encoded m.sides,m.layout,?_,m.payload.small,?_⟩
  · intro i live
    rw [e.keep _ (by unfold bank vault at *;omega) (by unfold bank;omega)]
    exact m.words i live
  intro i live
  have lim := PortRole.labelBound D i live
  have hi : ptr (base t D) i+1<vault t D.u := by
    unfold ptr base vault Job.N
    unfold physical at ord
    omega
  have low := (m.payload.small _ live).1
  unfold Item
  rw [e.keep _ (by omega) (by omega),e.keep _ (by omega) (by omega),e.val]
  exact m.payload.read i live

theorem Copied.protect (e : Recalled t u R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  refine ⟨?_,fun _ _=>congrFun e.field _,fun _ _ _=>congrFun e.val _,e.res⟩
  intro i ri _ b
  have := band u.n R
  exact e.keep _ (by omega) (by unfold mark spanShadow;omega)

#print axioms Copied.plan
#print axioms Copied.protect
#print axioms Copied.buffer
end PortAtlas
