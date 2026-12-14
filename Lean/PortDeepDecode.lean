import PortDeepSweep
import PortOwnerView
namespace PortDeep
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
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)

variable {b : Desk F P} {labels : Nat→Option Nat}

theorem Flip.marker (h : Flip x y T N V N) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels) (lo : 49≤T) (up : T+25*N≤V)
    (hi : i<N) : addressAt y T i=role (roles T N) (labels (b.s.g.block i)) := by
  have lim:=dir.slots.bounded i hi
  rw [addressAt,h.slotRead dir hi lo (by omega),h.left _ lim]
  exact marks.mark _ lim

theorem Flip.safe (h : Flip x y T N V N) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels) (lo : 49≤T) (up : T+25*N≤V)
    (i : Nat) (hi : i<N) : SafeAt y T i := by
  unfold SafeAt
  rw [h.slotRead dir hi lo (by omega),h.marker dir marks lo up hi]
  refine ⟨by unfold owner;omega,?_⟩
  cases labels (b.s.g.block i) with
  | none => exact Or.inl rfl
  | some d => exact Or.inr (show 49≤roles T N+d by unfold roles;omega)

theorem Flip.slopeAt (h : Flip x y T N V N) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels) (lo : 49≤T) (up : T+25*N≤V)
    (view : PortOwnerView.View a b tag labels)
    (words : ∀i∈a.shelf.axes,x.index (roles T N+i)=code (a.s.g.role i))
    (size : ∀i∈a.shelf.axes,i<N) (i : Nat) (hi : i∈a.shelf.axes) :
    rate y T N i=slope a tag i := by
  have eq (j : Nat) (hj : j∈a.shelf.axes) : y.index (roles T N+j)=code (a.s.g.role j) := by
    have m:=size _ hj
    rw [h.ix _ (by unfold roles;omega)
      (by unfold roles address mirror owner;intro k l;omega),words _ hj]
  rw [rate,word,h.marker dir marks lo up (size i hi),view.tags _ hi,eq i hi,slope]
  cases lab : tag (a.s.g.block i) with
  | none =>
    change decode (choose 0 _ _ _)=_
    rw [choose,ite_eq_left (Or.inl rfl),decodeCode]
  | some d =>
    have md := (view.anchors _ _ ((view.tags i hi).trans lab)).1
    change decode (choose (roles T N+d) _ _ (y.index (roles T N+d)))=_
    rw [eq d md,choose]
    by_cases e : i=d
    · subst d
      rw [ite_eq_left (Or.inr rfl),decodeCode];simp
    · rw [ite_eq_right (by unfold roles;omega),flipCode,decodeCode]
      simp only [ite_eq_right e]

def applyClock := (PortShadow.swap ;;ₚ pulse) ;;ₚ PortShadow.swap

structure Loaded (x : Ctrl F P) (N T V : Nat) : Prop where
  dim : x.index 1=N
  owners : x.index 19=T+2*N
  labels : x.index 20=mirror V N
  tags : x.index 21=roles T N
  output : x.index 23=base V N
  marked : x.index 28=T

theorem applyRun (sc : Scalars P) (u : Input F P) (g : Loaded x N T V)
    (lo : 49≤T) (up : T+25*N≤V)
    (net : Network u a tag w) (ports : Ports a tag w)
    (view : PortOwnerView.View a b tag labels) (dir : Directory T N x b.s)
    (marks : Mirror x N (roles T N) V labels)
    (words : ∀i∈a.shelf.axes,x.index (roles T N+i)=code (a.s.g.role i))
    (size : ∀i∈a.shelf.axes,i<N)
    (prev : Accurate x (base V N) a w) (pay : key x 12=δ) :
    ∃y,Runs sc u applyClock x y (57*N+15) ∧
      (∀i,i<10 ∨ 29<i → y.index i=x.index i) ∧
      (∀i,i<base V N ∨ base V N+2*N≤i → y.value i=x.value i) ∧
      y.field=x.field ∧ y.result=x.result ∧
      Accurate y (base V N) (a.bump δ) (w.tick a tag δ) := by
  obtain ⟨z,c,f⟩ := swapRaw sc u g.dim g.owners g.labels lo (by omega)
  have save (j : Nat) (e : j<24 ∨ j=28) : z.index j=x.index j :=
    f.ix _ (by omega) (by unfold owner address mirror;intro k l;omega)
  obtain ⟨z',r,s⟩ := pulseRun sc u ((save 1 (by decide)).trans g.dim)
    ((save 28 (by decide)).trans g.marked) ((save 21 (by decide)).trans g.tags)
    lo (by unfold base;omega) ((save 23 (by decide)).trans g.output) (f.safe dir marks lo up)
  obtain ⟨v,c',d⟩ := swapRaw sc u ((s.same 1 (by decide)).trans ((save _ (by decide)).trans g.dim))
    ((s.same 19 (by decide)).trans ((save _ (by decide)).trans g.owners))
    ((s.same 20 (by decide)).trans ((save _ (by decide)).trans g.labels)) lo (by omega)
  refine ⟨v,((c.seq r).seq c').mono (by omega),restored f s d lo (by omega),
    fun j h=>(congrFun d.val j).trans ((s.val j h).trans (congrFun f.val j)),
    d.field.trans (s.field.trans f.field),d.res.trans (s.res.trans f.res),?_⟩
  intro i hi
  change i∈a.shelf.axes at hi
  have same (j) : key v j=key z' j := by unfold key;rw [d.val]
  rw [same,s.affects _ (size i hi),f.slopeAt dir marks lo up view words size i hi,
    allHeights net ports hi δ]
  have src (j) : key z j=key x j := by unfold key;rw [f.val]
  rw [src,src,pay,prev i hi]

#print axioms Flip.marker
#print axioms Flip.safe
#print axioms Flip.slopeAt
#print axioms applyRun

end PortDeep
