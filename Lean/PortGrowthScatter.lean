import PortGrowthPeek
/-! Side-by-side bounded scatter into distinct fresh stripes. -/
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

structure Stroke (x y : Ctrl F P) (D S : Nat) : Prop where
  same : ∀i,i<10∨21<i→i≠D→i≠S→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def deposit := block [.save 16 21,.save 17 18]
def moveOps : List Atom := [.inc 10,.inc 12,.inc 13,.inc 13,.inc 14,.inc 16,.inc 17]
def shift := block moveOps
def scatter := (readBoth ;;ₚ deposit) ;;ₚ shift

theorem depositRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T U B D S m i) (low : 49≤S) (ord : S<D) :
    ∃y,Runs sc u deposit x y 2 ∧ Stroke x y (D+i) (S+i) ∧
      Beam y N T U B D S m i ∧ y.index (D+i)=x.index 21 ∧ y.index (S+i)=x.index 18 := by
  let y:=setI (setI x (D+i) (x.index 21)) (S+i) (x.index 18)
  have r : Runs sc u deposit x y 2:=by
    have h:=straight sc u x [.save 16 21,.save 17 18]
    simp only [after,act,a.slot,set_ne _ _ (show 17≠D+i by omega),
      set_ne _ _ (show 18≠D+i by omega),a.mask] at h
    exact h
  have keep (j) (p : j≠D+i) (q : j≠S+i) : y.index j=x.index j:=
    (set_ne _ _ q).trans (set_ne _ _ p)
  have same (j) (l : j≤22) : y.index j=x.index j:=keep _ (by omega) (by omega)
  exact ⟨y,r,⟨fun j _=>keep j,rfl,rfl,rfl⟩,⟨
      (same _ (by decide)).trans a.dim,(same _ (by decide)).trans a.count,
      (same _ (by decide)).trans a.zero,(same _ (by decide)).trans a.roster,
      (same _ (by decide)).trans a.label,(same _ (by decide)).trans a.price,
      (same _ (by decide)).trans a.one,(same _ (by decide)).trans a.slot,
      (same _ (by decide)).trans a.mask,(same _ (by decide)).trans a.tip⟩,
      (set_ne _ _ (by omega)).trans (set_eq _ _ _),set_eq _ _ _⟩

theorem shiftRun (sc : Scalars P) (u : Input F P) (a : Beam x N T U B D S m i) :
    ∃y,Runs sc u shift x y 7 ∧ Untouched x y 10 17 ∧ Beam y N T U B D S m (i+1) := by
  refine ⟨_,straight sc u x moveOps,⟨?_,rfl,rfl,rfl⟩,
    ⟨a.dim,?_,a.zero,?_,?_,?_,a.one,?_,?_,a.tip⟩⟩
  · intro j p;simp only [after,moveOps,act];repeat rw [set_ne _ _ (by omega)]
  · change x.index 10+1=_;rw [a.count]
  · change x.index 12+1=_;rw [a.roster,Nat.add_assoc]
  · change x.index 13+1+1=_;rw [a.label];unfold slot;omega
  · change x.index 14+1=_;rw [a.price,Nat.add_assoc]
  · change x.index 16+1=_;rw [a.slot,Nat.add_assoc]
  · change x.index 17+1=_;rw [a.mask,Nat.add_assoc]

theorem scatterRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T U B D S m i) (lo : 49≤U) (lb : 49≤B) (addr : 49≤x.index (slot T i))
    (low : 49≤S) (ord : S<D) :
    ∃y,Runs sc u scatter x y 20 ∧ Stroke x y (D+i) (S+i) ∧
      Beam y N T U B D S m (i+1) ∧ y.index (D+i)=x.index (B+i) ∧
      y.index (S+i)=peek x T U i m := by
  obtain ⟨v,r,p,q,h⟩:=readBothRun sc u a lo lb addr
  obtain ⟨z,f,g,s,l,t⟩:=depositRun sc u (a.copy p) low ord
  obtain ⟨y,b,c,e⟩:=shiftRun sc u s
  exact ⟨_,(r.seq f).seq b,⟨fun _ w p' q'=>(c.same _ (by omega)).trans
    ((g.same _ w p' q').trans (p.same _ (by omega))),c.field.trans (g.field.trans p.field),
    c.val.trans (g.val.trans p.val),c.res.trans (g.res.trans p.res)⟩,
    e,(c.same _ (by omega)).trans (l.trans h),(c.same _ (by omega)).trans (t.trans q)⟩
#print axioms depositRun
#print axioms shiftRun
#print axioms scatterRun

end PortGrowth
