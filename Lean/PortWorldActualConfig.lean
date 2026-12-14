import PortWorldInit
import PortWorldSpace
import PortLaneBills
import PortWorldRun
import PortLaneMatrixCold

/-! First scanner geometry obtained from the concrete cold launch. -/
namespace PortWorldActual
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open PortWorld (Init)
open PortWorld (zone clone frame speaker mode side names forbidden path Way Outer)
open PortRecordBank (Trees)
open PortScanSort (levels)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortWorld.Request t price D x}

def lower (prior : PortWorld.Request t price D x) (widest : Bool) :=
  if widest then (zone prior).R else x.index 2

theorem interim (prior : PortWorld.Request t price D x) (b : Bool) :
    x.index 2≤lower prior b ∧ lower prior b≤(zone prior).R := by
  have := PortWorld.highQ prior
  cases b <;> simp only [lower, Bool.false_eq_true,↓reduceIte] <;> omega

theorem early (prior : PortWorld.Request t price D x) : (zone prior).R≤clone prior := by
  have eq : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R :=
    (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
  rw [←eq]
  change x.index 2+512*D.N ≤ x.index 2+560*D.N
  omega

def config (b : Bool) (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    PortLaneScene.Config t D.u (prior.s) D.N (width D.u.n) (directory t D.u.n)
      (zone prior).heap y := by
  let g := zone prior
  have lo := (interim prior b).1
  have near := (interim prior b).2
  have hi : 128≤g.R := PortWorld.headerLow prior
  have sep := h.1.board.cache.sep
  have stack := h.2.2.2
  let bounds := PortWorldSpace.space h.1 wide
  exact
    { low := lower prior b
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
        (early prior) b),.inr b⟩
      width := wide
      top := Nat.le_trans hi sep.levels.2.1
      heap := fun i m => Nat.max_le.mpr ⟨Nat.le_trans hi (sep.bounds i m).1,
        Nat.le_trans near (sep.bounds i m).1⟩
      cache := bounds.2.1
      limit := Nat.add_le_add_right lo _
      matrix := bounds.2.2.1
      stack := by rw [h.2.1] at stack ⊢;exact stack
      root := by change 128≤g.R+(1-1);simpa using hi
      memSpace := by
        have k := bounds.1
        exact ⟨k.headerHi,Nat.le_trans k.labelEnd lo,Nat.le_trans k.ownersLeft lo,
          Nat.le_trans k.ownersRight lo,k.dirStart,Nat.le_trans k.dirEnd lo,k.scratch,
          k.base,k.vertical,k.cache.1,k.cache.2.imp_left (fun r => Nat.le_trans r lo)⟩
      beforeBanks := fun i u =>
        ⟨(bounds.2.2.2 i u).1,Nat.lt_of_lt_of_le (bounds.2.2.2 i u).2 lo⟩ }

theorem sender (b : Bool) (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (r : Way prior) :
    PortLaneScene.pointer (config b h wide) r (speaker prior r) ∧
      y.index (speaker prior r)=(config b h wide).forbid r+1 := by
  obtain ⟨a,k,c,_,e,_⟩ := h.1.inverted (PortWorld.senderMem prior r)
  exact ⟨⟨a,Nat.lt_of_lt_of_le k (interim prior b).1,e⟩,c⟩

theorem levelBound (b : Bool) (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    (config b h wide).levels≤FiveIndexCost.depth D.N ∧
      (zone prior).depth≤PortDeadlineBudget.height D.N := by
  exact ⟨PortScanLane.height (Nat.le_refl D.N), h.1.toPadded.depthLe⟩

theorem bill (b : Bool) (h : Init (2*D.N) prior y trees) (wide : 128≤header t) (reads : Nat) :
    (PortLaneScene.budget (config b h wide)+2)*(reads+1)+4 ≤ 6*(reads+1)*PortScanTariff.packet t D.u.n := by
  obtain ⟨l,m⟩ := levelBound b h wide
  exact PortLaneBills.actual _ D.positive (Nat.le_refl D.N) l m reads

theorem room (b : Bool) (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (bound : z.index 60≤clone prior+(2*D.N)*(8*levels D.N))
    (q : Nat) (card : q≤D.N*D.N) :
    z.index 60+4*(config b h wide).levels*q≤(config b h wide).scratch := by
  change z.index 60+(4*levels D.N)*q≤y.index 87
  have f := h.2.2.1
  rw [h.1.floor] at f
  change (clone prior)+(2*D.N)*(8*levels D.N+4*levels D.N)+
    (D.N*D.N)*(4*levels D.N)+4*levels D.N≤y.index 87 at f
  have p := Nat.mul_le_mul_left (4*levels D.N) card
  rw [Nat.mul_comm (4*levels D.N) (D.N*D.N)] at p
  rw [Nat.mul_add] at f
  omega

theorem outerFrames (b : Bool) (_h : Init (2*D.N) prior y trees) (o : Outer prior y z) (wide : 128≤header t) :
    PortScanArena.Protected t D.u (lower prior b) y z ∧
      (∀ i,128≤i → i<lower prior b → z.index i=y.index i) := by
  obtain ⟨lo,near⟩ := interim prior b
  have lowTape (i : Nat) (l : 128≤i) (r : i<lower prior b) : z.index i=y.index i :=
    o.keep i (.inr (.inl ⟨l,by omega⟩))
  refine ⟨⟨?_,fun i _ => congrFun o.field i,fun i l r => o.val i l (by omega),o.res⟩,lowTape⟩
  intro i use _ ok
  rcases ok with low|up
  · rcases use with small|id|head
    · exact o.keep i (.inl (by omega))
    · exact o.keep i (.inl (by omega))
    exact lowTape i (by omega) low
  · exact o.keep i (.inr (.inr (Nat.le_trans (Nat.add_le_add_right lo _) up)))

theorem matrix (h : Init (2*D.N) prior y trees) (o : Outer prior y z)
    (wide : 128≤header t) :
    StencilRankLayout.Live t (prior.s) D.N (width D.u.n) (PortLaneRAMRead.tape z) ∧
      StencilIndexState.Indexed t D.N (width D.u.n) (directory t D.u.n) (PortLaneRAMRead.tape z) := by
  have facts := PortWorldSpace.space h.1 wide
  have low := PortWorld.highQ prior
  have pre := PortScanArena.below t D.u
  have hs : 128≤x.index 2 := by have := h.1.arena.above;have := pre.2.2.1;omega
  have high : 128≤PortScanArena.limit D.u.n (x.index 2) :=
    Nat.le_trans hs (Nat.le_add_right _ _)
  have buf := h.1.chart.buffer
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
end PortWorldActual


