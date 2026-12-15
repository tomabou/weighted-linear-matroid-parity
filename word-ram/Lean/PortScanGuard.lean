import PortScanArena
import PortFreshHold
import PortRawPath

/-!
Survival of the caller index band. A record is protected through
fresh-pair mutation, roster updates, cursor queue + positional replay,
and full or automatic materialization (including index relinking).
-/
namespace PortScanArena
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched hop jumped hopRun)
open PortBill (physical)
open PortFreshBank (top base cap Space before)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat}


open PortPivot (Bid)
open PortRoster (Roster)
open FiveBound (width)

structure Guard (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  baseOk : x.index (header t+1)≤y.index (header t+1)
  fixed : ∀ i, top t u≤i → i<x.index (header t+1) → y.index i=x.index i

theorem Guard.trans (a : Guard t u x y) (b : Guard t u y z) : Guard t u x z :=
  ⟨Nat.le_trans a.baseOk b.baseOk,fun i l h=>
    (b.fixed _ l (Nat.lt_of_lt_of_le h a.baseOk)).trans (a.fixed i l h)⟩

theorem Arena.bounds (h : Arena t u R x) : R≤limit u.n R ∧ top t u+8≤x.index (header t+1) :=
  ⟨Nat.le_add_right _ _,Nat.le_trans h.above (Nat.le_trans (Nat.le_add_right _ _) h.safe)⟩

theorem Guard.keep (h : Arena t u R x) (f : Guard t u x y) : Arena t u R y := by
  have := h.bounds.2
  exact ⟨h.above,Nat.le_trans h.safe f.baseOk,(f.fixed _ (by omega) (by omega)).trans h.first,
    (f.fixed _ (by omega) (by omega)).trans h.last⟩

theorem Guard.data (f : Guard t u x y) (h : Arena t u R x) (i : Nat)
    (lo : R≤i) (hi : i<limit u.n R) : y.index i=x.index i :=
  f.fixed _ (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans h.above lo))
    (Nat.lt_of_lt_of_le hi h.safe)

theorem Guard.relinked
    (fr : StencilRelink.Frame t (64*u.n) (directory t u.n) (tape x) (tape y)) :
    Guard t u x y :=
  ⟨fr.base,fun _ lo hi=>fr.free _ (Nat.le_trans (below t u).2.2.2 lo) hi⟩

theorem Guard.fresh (f : PortFreshBank.Frame t u x y) : Guard t u x y := by
  have a := before t u
  have : 49≤top t u := by unfold top;omega
  exact ⟨Nat.le_of_eq (f.same _ (by omega) (.inl (by omega))).symm,
    fun _ lo _=>f.same _ (by omega) (.inr lo)⟩

theorem Guard.roster (f : PortRoster.Frame t u x y) : Guard t u x y := by
  have a := PortRoster.bounds t u
  have := (PortRoster.regions t u).labels
  have : extent t u+64*u.n≤top t u := by unfold top base physical;omega
  exact ⟨Nat.le_of_eq (f.same _ (by omega) (by omega) (by omega)).symm,
    fun _ _ _=>f.same _ (by omega) (by omega) (by omega)⟩

theorem Guard.far (same : ∀ i, top t u≤i → y.index i=x.index i)
    (high : y.index (header t+1)=x.index (header t+1)) : Guard t u x y :=
  ⟨Nat.le_of_eq high.symm,fun i l _=>same i l⟩

variable [Field F] [DecidableEq F]
    {Q : ParityInit.Table Nat F} {v : PortPrefix.Book F P}
    {s : FiveStore.Store F} {pairs : StencilPivotQueue.Pairs} {resume : Nat}
    {d : Bid} {S : Labels} {r : Roster} {A B X Y : List Nat}

theorem Guard.raw (out : PortRawPath.Returned t u d S A B v s x r X Y pairs resume y) :
    Guard t u x y := by
  obtain ⟨a,fr,result⟩ := out.actual
  exact ⟨Nat.le_trans (Guard.roster fr).baseOk result.base, fun i lo hi=>
    out.fixed i (by unfold top base physical at lo; omega) hi⟩

theorem Guard.replay (out : PortRosterTransaction.Returned t u d S Q v s x r X Y pairs resume y) :
    Guard t u x y := by
  obtain ⟨a,Q',fr,st,_⟩ := out.actual
  exact ⟨Nat.le_trans (Guard.roster fr).baseOk st.output.base,fun i lo hi=>
    out.fixed i (by unfold top base physical at lo;omega) hi⟩

variable [IntModule P] [LE P] [DecidableLE P]
theorem reload (sc : Scalars P) (h : Space t u x) (arena : Arena t u R x)
    (large : 128≤header t)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)) :
    ∃ y, Runs sc u (PortScanMeta.fetch t) x y (PortScanMeta.fee (physical u.n)+1) ∧
      Arena t u R y ∧ Guard t u x y ∧ y.index 97=R ∧
      Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y) ∧
      Untouched x y 10 97 ∧ (∀ j, 21<j → j≠97 → y.index j=x.index j) := by
  obtain ⟨y,e,f,r,w⟩ := PortScanMeta.fetchRun sc h
  have lo := below t u
  have g : Guard t u x y :=
    Guard.far (fun _ _=>f.same _ (by omega)) (f.same _ (by omega))
  refine ⟨y,e,g.keep arena,g,r.trans arena.first,?_,f,w⟩
  apply StencilPivotWindow.keep b
  · intro i cond
    have hi := arena.bounds.2
    change i<7 ∨ i=9 ∨ _ ∨ x.index (header t+1)≤i at cond
    exact f.same i (by omega)
  · intro i _;exact congrFun f.field i

#print axioms Guard.replay
#print axioms Guard.raw
#print axioms reload
end PortScanArena

