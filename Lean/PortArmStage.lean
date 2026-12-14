import PortArmPost
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The old owner table and absorbing block mask determine both the
exact retirement stream and the post-fold tags. This pass runs *before*
the destructive pop and rank operation. Its output survives either
branch of that operation. -/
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

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}

open PortFreshBank (Space Stored)
open ForestLine.Executable (Book Cutout)
open PortScanArena (Protected location)
variable {s : Book P} {c : Cutout} {xs : List Nat}

structure Stage (tab : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ j,j<10 ∨ (23<j ∧ j≠27)→
    j<bank (mark u.n R) (physical u.n) ∨ last (mark u.n R) (physical u.n)≤j→
    y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Stage.protected (h : Stage tab u R x y) (hn : 0<physical u.n) :
    Protected tab u R x y := by
  have := location u.n R
  have := StencilPivotWindow.ceiling tab
  refine ⟨?_,fun _ _=>congrFun h.field _,fun _ _ _=>congrFun h.val _,h.res⟩
  intro i lo _ hi
  exact h.keep _ (by omega) (by unfold bank last;omega)

theorem Stage.arg (h : Stage tab u R x y) (ar : Arena tab u R x) (l : 23<i)
    (a : i<37) (n : i≠27) : y.index i=x.index i := by
  have := (room ar).2.1
  exact h.keep _ (by omega) (by unfold bank mark;omega)

theorem Stage.marked (h : Stage tab u R x y) (ar : Arena tab u R x)
    (m : Marked (mark u.n R) (physical u.n) x s c) :
    Marked (mark u.n R) (physical u.n) y s c := by
  have := (room ar).2.1
  have a := location u.n R
  refine ⟨m.directory.copy ?_,?_,m.root,(h.arg ar (by decide) (by decide)
    (by decide)).trans m.leader,(h.arg ar (by decide) (by decide) (by decide)).trans m.previous⟩
  · intro j l m
    exact h.keep _ (by omega) (by unfold limit at m;unfold bank;omega)
  intro j l
  rw [h.keep _ (by unfold owner;omega) (by unfold owner bank;omega),m.painted _ l]

def stage (t : Table) := peek t ;;ₚ address t ;;ₚ gather
def allowance (N : Nat) := 519*N+113

theorem Tagged.move (h : Tagged T N x tag) (lo : 37≤T)
    (same : ∀ i,37≤i→y.index i=x.index i) :
    Tagged T N y tag :=
  fun _ m=>(same _ (by unfold bank;omega)).trans (h _ m)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem stageRun (sc : Scalars P) (h : Space tab u x) (raw : Stored tab u x (k::xs))
    (ar : Arena tab u R x) (dim : x.index 1=physical u.n)
    (m : Marked (mark u.n R) (physical u.n) x s c)
    (old : Tagged (mark u.n R) (physical u.n) x tag)
    (prev : x.index 24=encode (s.before c)) :
    ∃ y,Runs sc u (stage tab) x y (allowance (physical u.n)) ∧ Stage tab u R x y ∧
      Tagged (mark u.n R) (physical u.n) y
        (next tag (c.keys s.g.block) (s.tipKey c) ((s.before c).map fun _=>2*k+1)) ∧
      Parcel (mark u.n R) (physical u.n) (roster tag (c.keys s.g.block) (physical u.n)) y := by
  obtain ⟨v,e,p,_,b⟩ := peekRun sc h raw
  have f := (stay p tab u R).protected
  have lay := (f.mask ar).space h ((f.strong ar.above).2.1.trans h.dim)
  obtain ⟨a,g,q,r⟩ := addressRun sc lay (f.arena ar) ((p.same _ (by decide)).trans dim)
  have hi := (room ar).2.1
  have loc := location u.n R
  have st : Stage tab u R x a := ⟨fun i l _=>
    (q.keep i (by omega)).trans (p.same i (by omega)),q.field.trans p.field,
    q.val.trans p.val,q.res.trans p.res⟩
  have start : a.index 12=mark u.n R := r.ptr
  have bud := r.bud.trans b
  have m' := st.marked ar m
  have mark' := old.move (y:=a) (by omega) (fun _ i=>
    (q.keep _ (by omega)).trans (p.same _ (by omega)))
  obtain ⟨y,j,guard,wrote,out⟩ := collect sc u (by omega) r.dim start r.zero
    m'.painted mark' m'.leader ((st.arg ar (by decide) (by decide) (by decide)).trans prev) bud
  exact ⟨y,(e.seq (g.seq j)).mono (by unfold allowance;omega),
    ⟨fun _ l b=>(guard.keep _ (by omega) b).trans (st.keep _ l b),
      guard.field.trans st.field,guard.val.trans st.val,guard.res.trans st.res⟩,wrote,out⟩

#print axioms Stage.protected
#print axioms Stage.marked
#print axioms stageRun
end Donor
end PortArm
