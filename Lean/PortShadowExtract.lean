import PortShadowReentry
/-! Read the negated lower score of each physical slot to recover the exact exposed height. -/
namespace PortShadow
open PortGauge.Cache (lower)
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortRefresh (twin twinRun)

def extractScoresOne := twin true ;;ₚ block [.inc 12,.inc 12,.inc 15]
def extractScores := block [.lit 15 0] ;;ₚ loop (.le 1 15) extractScoresOne

structure Scored (x y : Ctrl F P) (U D i : Nat) : Prop extends Only x y D i where
  read : ∀j<i,key y (ptr D j)= -key x (lower U j)

structure Extracting (x y : Ctrl F P) (U D i : Nat) : Prop extends Scored x y U D i where
  src : y.index 12=lower U i
  dst : y.index 13=ptr D i
  count : y.index 15=i

theorem Extracting.next (sc : Scalars P) (u : Input F P) (h : Extracting x y U D i)
    (sep : D+2*N≤U) (_lt : i<N) :
    ∃z,Runs sc u extractScoresOne y z 11 ∧ Extracting x z U D (i+1) := by
  obtain ⟨z,p,g⟩ := twinRun sc u true h.src h.dst (by unfold ptr lower;omega)
  refine ⟨_,p.seq (straight sc u z [.inc 12,.inc 12,.inc 15]),⟨⟨fun l b=>
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans ((g.keep _ (by omega) (by omega)).trans (h.ix _ b)))),
    fun j b=>(g.vals j (by unfold ptr;omega)).trans (h.val j (by omega)),
    g.field.trans h.field,g.res.trans h.res⟩,?_⟩,?_,?_,?_⟩
  · intro j b
    change key z _=_
    by_cases e : j=i
    · subst j
      rw [g.copy]
      change -key y (lower U i)=_
      unfold key
      rw [h.val _ (by unfold lower;omega),h.val _ (by unfold lower;omega)]
    refine Eq.trans ?_ (h.read j (by omega))
    unfold key
    rw [g.vals _ (by unfold ptr;omega),g.vals _ (by unfold ptr;omega)]
  · change z.index 12+1+1=_;rw [g.src];unfold lower;omega
  · change z.index 13=_;rw [g.dst];unfold ptr;omega
  change z.index 15+1=_
  rw [g.keep _ (by decide) (by decide),h.count]

theorem extractScoresRun (sc : Scalars P) (u : Input F P) (size : x.index 1=N)
    (src : x.index 12=lower U 0) (dst : x.index 13=D) (sep : D+2*N≤U) :
    ∃y,Runs sc u extractScores x y (13*N+2) ∧ Scored x y U D N := by
  let v := setI x 15 0
  have start : Extracting x v U D 0 := ⟨⟨⟨fun i h=>set_ne _ _ (by omega),fun _ _=>rfl,rfl,rfl⟩,
    fun _ h=>False.elim (by omega)⟩,src,dst,rfl⟩
  obtain ⟨y,q,h⟩ := iterate (sc:=sc) (u:=u) (n:=N) (k:=11) (d:=.le 1 15)
    (body:=extractScoresOne) (fun i z=>Extracting x z U D i) start
    (fun _ lt _ h=>⟨by rw [test,h.count,h.ix _ (by decide),size];omega,h.next sc u sep lt⟩)
    (fun _ h=>by rw [test,h.count,h.ix _ (by decide),size];omega)
  have a : Runs sc u (block [.lit 15 0]) x v 1 := straight sc u x _
  exact ⟨y,(a.seq q).mono (by omega),h.toScored⟩

theorem Scored.prepend (old : Untouched x y 10 36) (p : Scored y z U D N) : Scored x z U D N := by
  refine ⟨⟨fun i l=>(p.ix i l).trans (old.same i l),
    fun i l=>(p.val i l).trans (congrFun old.val i),
    p.field.trans old.field,p.res.trans old.res⟩,?_⟩
  intro j l
  rw [p.read _ l,key,key,old.val]

#print axioms Extracting.next
#print axioms extractScoresRun
#print axioms Scored.prepend

end PortShadow
