import PortStripsBoot
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read Word
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass Track)
open PortZero (lanes Queue)
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRefresh (Plan Prices Filled tail)
open PortOrder (Word Quiet endAt commands commandsRun)
open PortChart.Replay (jumped)
open PortZero (root)
variable [DecidableEq P]

open PortZero (Hold Market Account)
open PortRecordBank (Trees)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
open PortDeadlineMerge (key)
variable {trees : Trees} {s : Store F}


structure Bridge (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, (i<7 ∨ i=9 ∨ (22≤i ∧ i≤35) ∨ 96<i) →
    (i<output n R ∨ stop n R≤i) → y.index i=x.index i
  val : ∀ i,10≤i → y.value i=x.value i
  mem : ∀ i,3≤i → y.field i=x.field i
  res : y.result=x.result

theorem Bridge.protect (h : Bridge u.n R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  refine ⟨?_,h.mem,fun _ l _=>h.val _ (by omega),h.res⟩
  intro i l _ g
  apply h.keep i (by omega)
  have bound := (PortScanArena.location u.n R).2.2
  unfold PortScanArena.dynamic at bound
  unfold output stop
  omega

theorem Bridge.hold (f : Bridge n R x y) (g : Hold y z) : Bridge n R x z := by
  refine ⟨?_,fun i h=>(g.val _ h).trans (f.val i h),fun i h=>(g.mem _ h).trans (f.mem i h),
    g.res.trans f.res⟩
  intro i k l
  exact (g.keep _ (by unfold PortZero.fixed;omega) (by omega)).trans (f.keep i k l)

theorem Bridge.copy (f : Bridge u.n R x y) (b : 100≤R) (g : Board t u R a x) :
    Board t u R a y := by
  apply g.copy
  intro i l k
  exact f.keep i (by unfold base at l;omega) (.inl k)

theorem Bridge.words (f : Bridge n R x y) (b : 100≤R) (w : Words n R x a) :
    Words n R y a := by
  intro i m
  rw [f.keep _ (by unfold bank;omega) (by unfold bank stop;omega),w i m]

theorem Bridge.prices (f : Bridge n R x y) (l : 100≤i) : key y i=key x i := by
  rw [key,key,f.val _ (by omega),f.val _ (by omega)]

theorem Bridge.early (f : Bridge n R x y) (l : 100≤i) (k : i<R) : y.index i=x.index i :=
  f.keep i (by omega) (.inl (by unfold output;omega))

structure Wired (t : Table) (u : Input F P) (R : Nat) (a : Desk F P)
    (x y : Ctrl F P) : Prop extends Bridge u.n R x y where
  roots : ∀ row,y.index (root row)=x.index (tail u.n R true row-1)
  queue : Queue a (queueBase t u) y

def wire (t : Table) := setup t ;;ₚ streams

theorem wireRun (sc : Scalars P) (h : Plan t u R x r a) (wide : 128≤header t)
    (board : Board t u R a x) :
    ∃ y,Runs sc u (wire t) x y (1052*physical u.n+168) ∧ Wired t u R a x y := by
  obtain ⟨b,g,v,w,o,p,hb⟩ := setupRun sc h wide board
  obtain ⟨y,j,f,s,m⟩ := w.batchRun sc o p
  have hi := f.high
  refine ⟨y,(g.seq j).mono (by omega),⟨⟨?_,fun _ _=>congrFun (f.val.trans v.val) _,
    fun _ l=>(congrFun f.field _).trans (v.field _ l),f.res.trans v.res⟩,?_,s⟩⟩
  · intro i k l
    exact (f.keep _ (by unfold spare;omega) (by omega) (by omega)).trans (v.keep _ (by omega))
  intro row
  exact (f.keep _ (by cases row <;> decide) (by cases row <;> decide)
    (by cases row <;> unfold root <;> simp <;> omega)).trans (hb row)

#print axioms wireRun
end PortStrips
