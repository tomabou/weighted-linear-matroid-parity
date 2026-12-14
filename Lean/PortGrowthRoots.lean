import PortGrowthRetain
/-! Recover all source and destination vector bases via the fresh-bank layout,
registry root and owner-indexed read-only locator. No multiplication instruction. -/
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

def fixed (i : Nat) := i<10 ∨ 24≤i ∧ i<30 ∨ 36<i
structure Control (x y : Ctrl F P) : Prop where
  same : ∀i,fixed i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Control.thenDo (h : Control x y) (q : Control y z) : Control x z :=
  ⟨fun _ p=>(q.same _ p).trans (h.same _ p),q.field.trans h.field,
    q.val.trans h.val,q.res.trans h.res⟩

structure Roots (x : Ctrl F P) (n R k U : Nat) : Prop where
  size : x.index 1=physical n
  tip : x.index 22=2*k
  label : x.index 35=mark n R
  role : x.index 36=bank n R
  roster : x.index 12=U
  vault : x.index (rootCell R (physical n))=PortGauge.Trim.Yard.vault n R

def roots (t : Table) := PortRole.locateBoth t ;;ₚ PortRoster.prep t

theorem rootsRun (sc : Scalars P) (sp : Space t u x) (raw : Stored t u x (k::xs))
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (rg : Registry x (physical u.n) R (vault u.n R) d) :
    ∃y,Runs sc u (roots t) x y (493*physical u.n+96) ∧ Control x y ∧
      Roots y u.n R k (extent t u) := by
  obtain ⟨v,f,a⟩:=PortRole.locateBothRun sc sp raw ar dim
  have low:=PortFreshBank.before t u
  have high (i) (l : 49≤i) : v.index i=x.index i:=a.keep i (by omega)
  have lay : Layout t u v:=⟨(high _ low.1).trans sp.dim,(high _ (by omega)).trans sp.pairs,
    sp.small,by rw [high _ (by omega)];exact sp.room⟩
  obtain ⟨y,g,b,c⟩:=PortRoster.prepRun sc lay
  have ctl : Control x y:=⟨fun i l=>(b.same _ (by unfold fixed at l;omega)).trans
    (a.keep _ (by unfold fixed at l;omega)),b.field.trans a.field,b.val.trans a.val,
    b.res.trans a.res⟩
  have h:=sp.legal
  refine ⟨y,(f.seq g).mono (by unfold physical;omega),ctl,
    ⟨(ctl.same _ (by unfold fixed;omega)).trans dim,(b.same _ (by omega)).trans a.tip,
     (b.same _ (by omega)).trans a.tag,(b.same _ (by omega)).trans a.role,c.memory,?_⟩⟩
  exact (ctl.same _ (by unfold fixed rootCell physical;omega)).trans rg.base

def firstOps : List Atom := [.mov 13 35,.mov 14 36,.lit 10 0,.lit 15 1]
def consult := ((block firstOps ;;ₚ hop 36 1 18) ;;ₚ block [.get 30 36]) ;;ₚ hop 30 1 12

structure Start (x : Ctrl F P) (n R k U : Nat) : Prop where
  size : x.index 1=physical n
  count : x.index 10=0
  roster : x.index 12=U
  label : x.index 13=mark n R
  role : x.index 14=bank n R
  one : x.index 15=1
  tip : x.index 22=2*k
  table : x.index 30=PortSeat.table n R

theorem consultRun (sc : Scalars P) (u : Input F P) (a : Roots x n R k U)
    (pos : 64≤physical n) :
    ∃y,Runs sc u consult x y (36*physical n+9) ∧ Control x y ∧ Start y n R k U := by
  let y:=after sc x firstOps
  let v:=jumped y 36 18 (physical n)
  let z:=setI v 30 (v.index (v.index 36))
  have s : Runs sc u (block firstOps) x y 4:=straight sc u x _
  have p:=hopRun sc u y 36 1 18 (by decide) (by decide) (by decide)
  have r : Runs sc u (block [.get 30 36]) v z 1:=straight sc u v _
  have q:=hopRun sc u z 30 1 12 (by decide) (by decide) (by decide)
  rw [show y.index 1=physical n from a.size] at p
  rw [show z.index 1=physical n from a.size] at q
  have eq : v.index 36=rootCell R (physical n):=by
    change x.index 36+physical n*18=_
    rw [a.role];unfold bank rootCell;omega
  have j : z.index 30=vault n R:=by
    change v.index (v.index 36)=_
    rw [eq];simp only [v,jumped,y,firstOps,after,act]
    repeat rw [set_ne _ _ (by unfold rootCell;omega)]
    exact a.vault
  refine ⟨_,(((s.seq p).seq r).seq q).mono (by omega),⟨?_,rfl,rfl,rfl⟩,
    ⟨a.size,rfl,a.roster,a.label,a.role,rfl,a.tip,?_⟩⟩
  · intro i l;unfold fixed at l
    simp only [jumped,z,v,y,firstOps,after,act];repeat rw [set_ne _ _ (by omega)]
  change z.index 30+physical n*12=_
  rw [j,table,Nat.mul_comm]
#print axioms Control.thenDo
#print axioms rootsRun
#print axioms consultRun

end PortGrowth
