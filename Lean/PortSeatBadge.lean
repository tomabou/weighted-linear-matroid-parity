import PortSeatWalk
/-! Read the final owner of each bud. Only the outermost surviving cut acquires an active tag. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit.Reopen (blockAt budAxis)
theorem admitted (a : Vault sc u g w) (even : u.m%2=0)
    (m : k∈w.cs) (q : Directory (mark u.n R) (physical u.n) x (desk u g w origin routes).s)
    (l : bud w k<physical u.n) :
    encode (marker u w (grand u+k)) =
      if x.index (slot (mark u.n R) (bud w k))=operator u R k then bud w k+1 else 0 := by
  have equivalence : x.index (slot (mark u.n R) (bud w k))=operator u R k ↔
      headKey w (bud w k)=some k := by
    rw [q.slots.addr _ l,←blockAt a even (budAxis a m)]
    change (owner _ _ (PortChart.Exit.Reopen.block u w (bud w k))=operator _ _ _) ↔ _
    unfold operator owner;omega
  simp only [marker,Nat.add_sub_cancel_left,Nat.le_add_right,true_and]
  by_cases e : headKey w (bud w k)=some k
  · rw [ite_eq_left e,ite_eq_left (equivalence.mpr e)];rfl
  rw [ite_eq_right e,ite_eq_right (fun l=>e (equivalence.mp l))];rfl

def inspectOps : List Atom := [.get 33 21,.mov 34 16,.mov 35 26,.inc 35]
def inspect := ((pilot ;;ₚ hop 21 26 2) ;;ₚ block inspectOps) ;;ₚ hop 34 28 1

structure Readout (u : Input F P) (R B E : Nat) (x y : Ctrl F P) (w : Books P) (k : Nat) : Prop where
  quiet : Untouched x y 11 35
  setup : Control u R B E y
  who : y.index 25=operator u R k
  zero : y.index 27=0
  actual : y.index 33=x.index (slot (mark u.n R) (bud w k))
  loc : y.index 34=tag u R k
  name : y.index 35=bud w k+1

theorem inspectRun (sc : Scalars P)
    (c : Control u R B E x) (a : Face u.n R x B w routes k) (h : Fits u R w)
    (m : k∈w.cs) :
    ∃y,Runs sc u inspect x y (16*physical u.n+26) ∧ Readout u R B E x y w k := by
  obtain ⟨v,r,f,base,lab,p⟩:=pilotRun sc c h.room a
  have first:=hopRun sc u v 21 26 2 (by decide) (by decide) (by decide)
  rw [p.donor] at first
  let b:=jumped v 21 2 (bud w k)
  have atB : b.index 21=slot (mark u.n R) (bud w k) := by
    change v.index 21+bud w k*2=_
    rw [p.atSlot];unfold slot;omega
  let z:=after sc b inspectOps
  have q : Runs sc u (block inspectOps) b z 4 := straight sc u b _
  have second:=hopRun sc u z 34 28 1 (by decide) (by decide) (by decide)
  rw [show z.index 28=k from lab] at second
  let y:=jumped z 34 1 k
  have small:=h.bound k m
  have step:=h.buds k m
  have low:=h.room
  have same (i : Nat) (e : i≠11) (o : i≠21) (outside : i<33 ∨ 35<i) : y.index i=v.index i := by
    simp only [y,z,b,jumped,inspectOps,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,(((r.seq first).seq q).seq second).mono (by omega),
    ⟨fun _ l=>(same _ (by omega) (by omega) (by omega)).trans (f.same _ l),f.field,f.val,f.res⟩,
    base.move (fun _ _ n=>same _ n (by omega) (by omega)),p.who,p.zero,?_,?_,?_⟩
  · change b.index (b.index 21)=_
    rw [atB];unfold b jumped
    rw [set_ne _ _ (by unfold slot mark;omega),set_ne _ _ (by unfold slot mark;omega)]
    exact f.same _ (by unfold slot mark;omega)
  · change v.index 16+k*1=_
    rw [base.tag];unfold tag;omega
  change v.index 26+1=_
  rw [p.donor]

#print axioms admitted
#print axioms inspectRun

end PortSeat
