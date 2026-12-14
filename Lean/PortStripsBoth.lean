import PortStripsOrient
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
def both (a b : Nat) := install a ;;ₚ raise ;;ₚ install b

theorem both1 (sc : Scalars P) (board : Board t u R a x) (lo : 128≤R)
    (start : Triple t u R i x) (cap₁ : a.shelf.D.length<physical u.n)
    (cap₂ : a.shelf.E.length<physical u.n) (next : Desk F P)
    (b₁ : next.shelf.B=a.shelf.B) (b₂ : next.shelf.N=a.shelf.N)
    (e : next.shelf.D=i::a.shelf.D) (d : next.shelf.E=(i+1)::a.shelf.E) :
    ∃ y, Runs sc u (both 1 3) x y 38 ∧ Fence u.n R x y ∧ Board t u R next y := by
  obtain ⟨v,r₁,f₁,one,val₁,old,high⟩ := installRun board.D board.pos lo (by decide)
    board.rows cap₁ sc start
  obtain ⟨w,r₂,q₂,copy,val₂⟩ := raiseRun sc val₁ lo
  have above : 96<base u.n R := by unfold base;omega
  have fixed (k : Nat) (bound : k<4) :
      w.index (headAt u.n R k+1)=x.index (headAt u.n R k+1) :=
    (q₂.keep _ (by unfold headAt;omega)).trans (high _ bound)
  obtain ⟨y,r₃,f₃,two,_,stay,ceiling⟩ := installRun
    ((old 3 _ (by decide) (by decide) board.E).copy board.pos (by decide) copy)
    board.pos lo (by decide) ((fixed 3 (by decide)).trans board.cols) cap₂ sc val₂
  refine ⟨y,r₁.seq (r₂.seq r₃),(f₁.trans (Fence.ofQuiet q₂)).trans f₃,
    board.pos,?_,?_,?_,?_,(ceiling 1 (by decide)).trans ((fixed 1 (by decide)).trans board.rows),
      (ceiling 3 (by decide)).trans ((fixed 3 (by decide)).trans board.cols)⟩
  · rw [b₁]
    exact stay 0 _ (by decide) (by decide)
      ((old 0 _ (by decide) (by decide) board.B).copy board.pos (by decide) copy)
  · rw [e];exact stay 1 _ (by decide) (by decide) (one.copy board.pos (by decide) copy)
  · rw [b₂]
    exact stay 2 _ (by decide) (by decide)
      ((old 2 _ (by decide) (by decide) board.N).copy board.pos (by decide) copy)
  · rw [d];exact two

theorem both3 (sc : Scalars P) (board : Board t u R a x) (lo : 128≤R)
    (start : Triple t u R i x) (cap₁ : a.shelf.E.length<physical u.n)
    (cap₂ : a.shelf.D.length<physical u.n) (next : Desk F P)
    (b₁ : next.shelf.B=a.shelf.B) (b₂ : next.shelf.N=a.shelf.N)
    (e : next.shelf.E=i::a.shelf.E) (d : next.shelf.D=(i+1)::a.shelf.D) :
    ∃ y, Runs sc u (both 3 1) x y 38 ∧ Fence u.n R x y ∧ Board t u R next y := by
  obtain ⟨v,r₁,f₁,one,val₁,old,high⟩ := installRun board.E board.pos lo (by decide)
    board.cols cap₁ sc start
  obtain ⟨w,r₂,q₂,copy,val₂⟩ := raiseRun sc val₁ lo
  have above : 96<base u.n R := by unfold base;omega
  have fixed (k : Nat) (bound : k<4) :
      w.index (headAt u.n R k+1)=x.index (headAt u.n R k+1) :=
    (q₂.keep _ (by unfold headAt;omega)).trans (high _ bound)
  obtain ⟨y,r₃,f₃,two,_,stay,ceiling⟩ := installRun
    ((old 1 _ (by decide) (by decide) board.D).copy board.pos (by decide) copy)
    board.pos lo (by decide) ((fixed 1 (by decide)).trans board.rows) cap₂ sc val₂
  refine ⟨y,r₁.seq (r₂.seq r₃),(f₁.trans (Fence.ofQuiet q₂)).trans f₃,
    board.pos,?_,?_,?_,?_,(ceiling 1 (by decide)).trans ((fixed 1 (by decide)).trans board.rows),
      (ceiling 3 (by decide)).trans ((fixed 3 (by decide)).trans board.cols)⟩
  · rw [b₁]
    exact stay 0 _ (by decide) (by decide)
      ((old 0 _ (by decide) (by decide) board.B).copy board.pos (by decide) copy)
  · rw [d];exact two
  · rw [b₂]
    exact stay 2 _ (by decide) (by decide)
      ((old 2 _ (by decide) (by decide) board.N).copy board.pos (by decide) copy)
  · rw [e];exact stay 3 _ (by decide) (by decide) (one.copy board.pos (by decide) copy)

#print axioms both1
#print axioms both3
end PortStrips
