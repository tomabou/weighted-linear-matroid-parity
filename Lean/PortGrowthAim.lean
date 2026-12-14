import PortGrowthRoots
/-! Fixed-cost pointer resolution and single-hook publication. -/
namespace PortGrowth
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit (Books Vault OpenPhase area)
open PortChart.Exit.Reopen (bud tip)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner Marked)
open PortSeat (Locator Locked Hooks Held Owns ownerIndex handle depot table freshMask freshStripe headMasks)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {c : Cutout} {w : Books P} {routes : Nat→List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
open PortChart.Exit.Reopen.Gauge.Stack (birth extend retained)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortFreshBank (Stored)
open PortGauge.Trim.Yard.Files (rootCell)

theorem Control.locator (a : Control x y) (h : Locator x n R) (l : 49≤table n R) :
    Locator y n R := h.transport fun i p _=>a.same i (by unfold fixed;omega)

def readPair := block [.get 16 30,.inc 30,.get 17 30]
def aim := ((hop 30 22 1 ;;ₚ readPair) ;;ₚ hop 30 1 1) ;;ₚ block [.lit 11 0]

theorem aimRun (sc : Scalars P) (u : Input F P) (a : Start x n R k U)
    (p : 2*k+1<physical n) (h : Locator x n R) (lo : 49≤table n R) :
    ∃y,Runs sc u aim x y (8*physical n+8) ∧ Control x y ∧
      Beam y (physical n) (mark n R) U (bank n R) (freshStripe n R k) (freshMask n R k) (2*k) 0 ∧
      y.index 30=handle n R+(2*k+1) := by
  let v:=jumped x 30 1 (2*k)
  let z:=after sc v [.get 16 30,.inc 30,.get 17 30]
  let f:=jumped z 30 1 (physical n)
  have e:=hopRun sc u x 30 22 1 (by decide) (by decide) (by decide)
  rw [a.tip] at e
  have r : Runs sc u readPair v z 3:=straight sc u v _
  have j:=hopRun sc u z 30 1 1 (by decide) (by decide) (by decide)
  rw [show z.index 1=physical n from a.size] at j
  have s : Runs sc u (block [.lit 11 0]) f (setI f 11 0) 1:=straight sc u f _
  have eq : v.index 30=table n R+2*k:=by
    change x.index 30+2*k*1=_
    rw [a.table,Nat.mul_one]
  have fst : z.index 16=freshStripe n R k:=by
    change v.index (v.index 30)=_
    rw [eq];simp only [v,jumped]
    repeat rw [set_ne _ _ (by omega)]
    exact h.route k p
  have snd : z.index 17=freshMask n R k:=by
    change (setI (setI v 16 (v.index (v.index 30))) 30 (v.index 30+1)).index
      (v.index 30+1)=_
    rw [eq];simp only [v,jumped]
    repeat rw [set_ne _ _ (by omega)]
    exact h.support k p
  refine ⟨_,(((e.seq r).seq j).seq s).mono (by omega),⟨?_,rfl,rfl,rfl⟩,
    ⟨a.size,a.count,rfl,a.roster,a.label,a.role,a.one,fst,snd,a.tip⟩,?_⟩
  · intro i l;unfold fixed at l
    simp only [f,jumped,z,after,act,v];repeat rw [set_ne _ _ (by omega)]
  change v.index 30+1+physical n*1=_
  rw [eq];unfold table handle;omega

structure Pushed (x y : Ctrl F P) (n R k : Nat) : Prop where
  same : ∀j,fixed j→j≠handle n R+(2*k+1)→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  put : y.index (handle n R+(2*k+1))=freshStripe n R k

def publish := block [.save 30 16]
theorem publishRun (sc : Scalars P) (u : Input F P)
    (a : Beam x (physical n) (mark n R) U (bank n R) (freshStripe n R k) (freshMask n R k) (2*k) 0)
    (target : x.index 30=handle n R+(2*k+1)) (lo : 49≤handle n R) :
    ∃y,Runs sc u publish x y 1 ∧ Pushed x y n R k ∧
      Beam y (physical n) (mark n R) U (bank n R) (freshStripe n R k) (freshMask n R k) (2*k) 0 := by
  have z:=straight sc u x [.save 30 16]
  simp only [after,act,target,a.slot,Nat.add_zero] at z
  refine ⟨_,z,⟨fun _ _ e=>set_ne _ _ e,rfl,rfl,rfl,set_eq _ _ _⟩,?_⟩
  constructor <;> rw [set_ne _ _ (by omega)] <;>
    first | exact a.dim | exact a.count | exact a.zero | exact a.roster | exact a.label |
      exact a.price | exact a.one | exact a.slot | exact a.mask | exact a.tip

def prepare (t : Table) := ((roots t ;;ₚ consult) ;;ₚ aim) ;;ₚ publish
theorem prepareRun (sc : Scalars P) (sp : Space t u x) (raw : Stored t u x (k::xs))
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (rg : Registry x (physical u.n) R (vault u.n R) d)
    (p : 2*k+1<physical u.n) (h : Locator x u.n R) :
    ∃y,Runs sc u (prepare t) x y (537*physical u.n+114) ∧ Pushed x y u.n R k ∧
      Beam y (physical u.n) (mark u.n R) (extent t u) (bank u.n R)
        (freshStripe u.n R k) (freshMask u.n R k) (2*k) 0 := by
  have pos : 64≤physical u.n:=by have :=sp.legal;unfold physical;omega
  have lo : 49≤table u.n R:=by unfold table;omega
  obtain ⟨v,e,b,s⟩:=rootsRun sc sp raw ar dim rg
  obtain ⟨w,g,c,j⟩:=consultRun sc u s pos
  obtain ⟨z,r,m,l,target⟩:=aimRun sc u j p ((b.thenDo c).locator h lo) lo
  obtain ⟨y,n,q,t⟩:=publishRun sc u l target (by unfold handle;omega)
  have a:=(b.thenDo c).thenDo m
  exact ⟨_,(((e.seq g).seq r).seq n).mono (by omega),⟨fun i b l=>(q.same _ b l).trans
    (a.same i b),q.field.trans a.field,q.val.trans a.val,q.res.trans a.res,q.put⟩,t⟩
#print axioms Control.locator
#print axioms aimRun
#print axioms publishRun
#print axioms prepareRun

end PortGrowth
