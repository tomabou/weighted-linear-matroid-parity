import PortShadowCash
/-! An explicit double-word memcpy: the two origins need only be
non-overlapping. This handles both the opening transfer from the
exposed bank and the post-augmentation transfer from signed storage. -/
namespace PortShadow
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

def denseOne := twin false ;;ₚ block [.inc 15]
def dense := block [.lit 15 0] ;;ₚ loop (.le 1 15) denseOne

structure Copy (x y : Ctrl F P) (U D i : Nat) : Prop extends Only x y D i where
  read : ∀j<i,key y (ptr D j)=key x (ptr U j)

structure Moving (x y : Ctrl F P) (U D i : Nat) : Prop extends Copy x y U D i where
  src : y.index 12=ptr U i
  dst : y.index 13=ptr D i
  count : y.index 15=i

theorem Moving.next (sc : Scalars P) (u : Input F P) (h : Moving x y U D i)
    (sep : U+2*N≤D ∨ D+2*N≤U) (lt : i<N) :
    ∃z,Runs sc u denseOne y z 9 ∧ Moving x z U D (i+1) := by
  obtain ⟨z,p,g⟩ := twinRun sc u false h.src h.dst (by unfold ptr;omega)
  refine ⟨_,p.seq (straight sc u z [.inc 15]),⟨⟨fun l b=>
      (set_ne _ _ (by omega)).trans ((g.keep _ (by omega) (by omega)).trans (h.ix _ b)),
    fun j b=>(g.vals j (by unfold ptr;omega)).trans (h.val j (by omega)),
    g.field.trans h.field,g.res.trans h.res⟩,?_⟩,?_,?_,?_⟩
  · intro j b
    change key z _=_
    by_cases e : j=i
    · subst j
      rw [g.copy]
      change key y (ptr U i)=_
      unfold key
      rw [h.val _ (by unfold ptr;omega),h.val _ (by unfold ptr;omega)]
    refine Eq.trans ?_ (h.read j (by omega))
    unfold key
    rw [g.vals _ (by unfold ptr;omega),g.vals _ (by unfold ptr;omega)]
  · change z.index 12=_;rw [g.src];unfold ptr;omega
  · change z.index 13=_;rw [g.dst];unfold ptr;omega
  change z.index 15+1=_
  rw [g.keep _ (by decide) (by decide),h.count]

theorem denseRun (sc : Scalars P) (u : Input F P) (size : x.index 1=N)
    (src : x.index 12=U) (dst : x.index 13=D) (sep : U+2*N≤D ∨ D+2*N≤U) :
    ∃y,Runs sc u dense x y (11*N+2) ∧ Copy x y U D N := by
  let v := setI x 15 0
  have start : Moving x v U D 0 := ⟨⟨⟨fun i h=>set_ne _ _ (by omega),fun _ _=>rfl,rfl,rfl⟩,
    fun _ h=>False.elim (by omega)⟩,src,dst,rfl⟩
  obtain ⟨y,q,h⟩ := iterate (sc:=sc) (u:=u) (n:=N) (k:=9) (d:=.le 1 15)
    (body:=denseOne) (fun i z=>Moving x z U D i) start
    (fun _ lt _ h=>⟨by rw [test,h.count,h.ix _ (by decide),size];omega,h.next sc u sep lt⟩)
    (fun _ h=>by rw [test,h.count,h.ix _ (by decide),size];omega)
  have a : Runs sc u (block [.lit 15 0]) x v 1 := straight sc u x _
  exact ⟨y,(a.seq q).mono (by omega),h.toCopy⟩

theorem Copy.prepend (old : Untouched x y 10 36) (p : Copy y z U D N) : Copy x z U D N := by
  refine ⟨⟨fun i l=>(p.ix i l).trans (old.same i l),
    fun i l=>(p.val i l).trans (congrFun old.val i),
    p.field.trans old.field,p.res.trans old.res⟩,?_⟩
  intro j l
  rw [p.read _ l,key,key,old.val]

#print axioms Moving.next
#print axioms denseRun
#print axioms Copy.prepend

end PortShadow
