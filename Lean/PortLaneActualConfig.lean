import PortLaneColdLaunch
import PortLaneBills
import PortSeedIndex
import PortLaneMatrixCold

/-! First scanner geometry obtained from the concrete cold launch. -/
namespace PortLaneActual
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open PortLaneColdLaunch (Init)
open PortSeedPair (zone clone frame speaker mode side names forbidden path Way Outer)
open PortRecordBank (Trees)
open PortScanSort (levels)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D x}

def config (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    PortLaneScene.Config t D.u (PortScanRecovered.start D) D.N (width D.u.n) (directory t D.u.n)
      (zone prior).heap y := by
  let g := zone prior
  have near : x.index 2≤g.R := by
    change x.index 2≤x.index 2+24*PortBill.physical D.u.n
    omega
  have hi : 128≤g.R := PortSeedPair.headerLow prior
  have sep := h.1.board.cache.sep
  have stack := h.2.2.2
  let bounds := PortLaneColdSpace.space h.1 wide
  exact
    { low := x.index 2
      high := PortScanArena.limit D.u.n (x.index 2)
      base := g.Q
      border := g.D
      stop := g.Q
      cloneFloor := clone prior
      scratch := y.index 87
      levels := levels D.N
      send := speaker prior
      mode := mode prior
      row := side prior
      names := names prior
      forbid := forbidden prior
      jobs := path prior
      foot := frame prior
      clean := fun i p => p.1
      fresh := fun i b _ => ⟨Nat.le_trans hi (Nat.le_trans
        (show g.R≤clone prior from by change x.index 2+24*D.N≤x.index 2+512*D.N;omega) b),.inr b⟩
      width := wide
      top := Nat.le_trans hi sep.levels.2.1
      heap := fun i m => Nat.max_le.mpr ⟨Nat.le_trans hi (sep.bounds i m).1,
        Nat.le_trans near (sep.bounds i m).1⟩
      cache := bounds.2.1
      limit := Nat.le_refl _
      matrix := bounds.2.2.1
      stack := by rw [h.2.1] at stack ⊢;exact stack
      root := by change 128≤g.R+(1-1);simpa using hi
      memSpace := bounds.1
      beforeBanks := bounds.2.2.2 }

theorem sender (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (r : Way prior) :
    PortLaneScene.pointer (config h wide) r (speaker prior r) ∧
      y.index (speaker prior r)=(config h wide).forbid r+1 := by
  obtain ⟨a,b,c,_,e,_⟩ := h.1.inverted (PortSeedPair.senderMem prior r)
  exact ⟨⟨a,b,e⟩,c⟩

theorem levelBound (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    (config h wide).levels≤FiveIndexCost.depth D.N ∧
      (zone prior).depth≤PortDeadlineBudget.height D.N := by
  refine ⟨PortScanLane.height (Nat.le_refl D.N),?_⟩
  have l : (zone prior).depth≤levels D.N := PortRecordScale.depth D.u.n D.positive
  have p : D.N≤D.N*D.N := Nat.le_mul_of_pos_right _ (by change 0<64*D.u.n;have := D.positive;omega)
  exact Nat.le_trans l (Nat.succ_le_succ (FiveIndexCost.monotone p))

theorem bill (h : Init (2*D.N) prior y trees) (wide : 128≤header t) (reads : Nat) :
    (PortLaneScene.budget (config h wide)+2)*(reads+1)+4 ≤ 6*(reads+1)*PortScanTariff.packet t D.u.n := by
  obtain ⟨l,m⟩ := levelBound h wide
  exact PortLaneBills.actual _ D.positive (Nat.le_refl D.N) l m reads

theorem room (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (bound : z.index 60≤clone prior+(2*D.N)*(8*levels D.N))
    (q : Nat) (card : q≤D.N*D.N) :
    z.index 60+4*(config h wide).levels*q≤(config h wide).scratch := by
  change z.index 60+(4*levels D.N)*q≤y.index 87
  have f := h.2.2.1
  rw [h.1.floor] at f
  change (clone prior)+(2*D.N)*(8*levels D.N+4*levels D.N)+
    (D.N*D.N)*(4*levels D.N)+4*levels D.N≤y.index 87 at f
  have p := Nat.mul_le_mul_left (4*levels D.N) card
  rw [Nat.mul_comm (4*levels D.N) (D.N*D.N)] at p
  rw [Nat.mul_add] at f
  omega

theorem outerFrames (_h : Init (2*D.N) prior y trees) (o : Outer prior y z) (wide : 128≤header t) :
    PortScanArena.Protected t D.u (x.index 2) y z ∧
      (∀ i,128≤i → i<x.index 2 → z.index i=y.index i) := by
  have near : x.index 2≤(zone prior).R := by
    change x.index 2≤x.index 2+24*PortBill.physical D.u.n
    omega
  have lowTape (i : Nat) (l : 128≤i) (r : i<x.index 2) : z.index i=y.index i :=
    o.keep i (.inr (.inl ⟨l,by omega⟩))
  refine ⟨⟨?_,fun i _ => congrFun o.field i,fun i l r => o.val i l (by omega),o.res⟩,lowTape⟩
  intro i use _ ok
  rcases ok with low|up
  · rcases use with small|id|head
    · exact o.keep i (.inl (by omega))
    · exact o.keep i (.inl (by omega))
    exact lowTape i (by omega) low
  · exact o.keep i (.inr (.inr up))

theorem matrix (h : Init (2*D.N) prior y trees) (o : Outer prior y z)
    (wide : 128≤header t) :
    StencilRankLayout.Live t (PortScanRecovered.start D) D.N (width D.u.n) (PortLaneRAMRead.tape z) ∧
      StencilIndexState.Indexed t D.N (width D.u.n) (directory t D.u.n) (PortLaneRAMRead.tape z) := by
  have facts := PortLaneColdSpace.space h.1 wide
  have low : x.index 2≤(zone prior).R := by
    change x.index 2≤x.index 2+24*PortBill.physical D.u.n
    omega
  have pre := PortScanArena.below t D.u
  have hs : 128≤x.index 2 := by have := h.1.arena.above;have := pre.2.2.1;omega
  have high : 128≤PortScanArena.limit D.u.n (x.index 2) :=
    Nat.le_trans hs (Nat.le_add_right _ _)
  have buf := h.1.chart.first.resident.buffer
  apply PortLaneMatrixCold.maintain (lo:=x.index 2) (hi:=PortScanArena.limit D.u.n (x.index 2))
    wide (by omega) high facts.2.1 facts.1 buf.live buf.directory
  · intro i keep
    change z.index i=y.index i
    rcases keep with small|⟨hi,a|b⟩
    · exact o.keep i (.inl small)
    · exact o.keep i (.inr (.inl ⟨hi,by omega⟩))
    · exact o.keep i (.inr (.inr b))
  · intro i _
    exact congrFun o.field i

#print axioms matrix
#print axioms room
#print axioms bill
end PortLaneActual
