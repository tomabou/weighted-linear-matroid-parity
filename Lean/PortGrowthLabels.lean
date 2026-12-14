import PortGrowthStripes
/-! Correctness of the fresh support region and its immutable route bitmap. -/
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

theorem dormant (h : Shows N rr false g.rows g.cols) (l : i<N) :
    (rr i).code=0 ↔ i∉g.axes := by
  rw [Shelf.axes,List.mem_append,←h.rows _ l,←h.cols _ l]
  cases rr i <;> decide

theorem peekLabel (e : Encoded t u rr x) (s : Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (p : Marked T (physical u.n) x a.s c) (l : i<physical u.n) :
    peek x T (extent t u) i m=(area a c m i).toNat := by
  simp only [peek,e i l,dormant s l,p.directory.slots.addr i l,p.painted _ (p.directory.slots.bounded _ l)]
  by_cases h : i=m
  · simp [area,h]
  by_cases h' : i∈a.shelf.axes <;> simp [area,h,h']

theorem placed (st : a.s.before c=some r) (visible : i=m ∨ i∈a.shelf.axes) :
    i∈(a.clip c m d).shelf.axes := by
  change i∈(a.shelf.applyClip (a.tag c m d)).axes
  rw [Shelf.applyClip,show (a.tag c m d).stem=some r from st]
  dsimp only
  split <;> simp only [Shelf.prepare,Shelf.axes,Shelf.rows,Shelf.cols,List.mem_append,
    List.mem_cons,Desk.tag,Cutout.clip] at visible ⊢ <;> grind

theorem flag (e : Words n R x (a.clip c m d)) (st : a.s.before c=some r)
    (fresh : a.shelf.Fresh (a.tag c m d)) (reg : area a c m i=true) :
    x.index (bank n R+i)=(decide (i∈birth a c)).toNat := by
  rw [area,decide_eq_true_eq] at reg
  rw [e i (placed st (reg.imp_right And.left))]
  rcases reg with eq | ⟨here,active⟩
  · subst i
    have off : m∉a.shelf.axes:=fun h=>((show m≠m ∧ m≠d from Shelf.freed fresh h).1 rfl)
    simp [Desk.clip,Book.fold,PortClockShift.code,birth,off]
  have free : i≠m ∧ i≠d:=Shelf.freed fresh here
  have hit : a.s.activeKey c (a.s.g.block i):=active
  by_cases keep : a.s.keep c i <;>
    simp [Desk.clip,Book.fold,free.1,free.2,hit,keep,PortClockShift.code,birth,here]

theorem labels (f : Stripe x y T (extent t u) (bank u.n R) D S m (physical u.n))
    (e : Encoded t u rr x) (s : Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (p : Marked T (physical u.n) x a.s c) (w : Words u.n R x (a.clip c m d))
    (st : a.s.before c=some r) (fresh : a.shelf.Fresh (a.tag c m d)) :
    (∀i,i<physical u.n→y.index (S+i)=(area a c m i).toNat) ∧
    ∀i,i<physical u.n→area a c m i=true→y.index (D+i)=(decide (i∈birth a c)).toNat :=
  ⟨fun _ l=>(f.masks _ l).trans (peekLabel e s p l),fun _ l h=>(f.routes _ l).trans (flag w st fresh h)⟩
#print axioms dormant
#print axioms peekLabel
#print axioms placed
#print axioms flag
#print axioms labels

end PortGrowth
