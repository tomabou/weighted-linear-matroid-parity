import PortSwingLookup
namespace PortSwing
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

open PortRefresh (Plan)

structure Frame (x y : Ctrl F P) (n R : Nat) : Prop where
  same : ∀ i,i≠11→i<28∨35<i→i<bank n R∨bank n R+physical n≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.keep (a : Frame x y n R) :
    Keep x y 11 35 (bank n R) (bank n R+physical n) :=
  ⟨fun _ m e=>a.same _ (by omega) (by omega) e,a.field,a.val,a.res⟩

theorem bit (plan : Plan t u R x rr a) (small : d<physical u.n)
    (agree : ∀i∈a.shelf.axes,a.s.g.block i=a.s.g.block d→i≠d→
      w.sets k i=true ∧ (a.s.candidate i=true ↔ i∈routes k))
    (row : ∀i<physical u.n,w.sets k i=true→x.index (S+i)=(decide (i∈routes k)).toNat)
    (r : Nat) (p : i∈a.shelf.axes) :
    nextBit x (mark u.n R) (bank u.n R) S (x.index (slot (mark u.n R) d)) d i =
      code ((a.swing d r).s.g.role i) := by
  have h:=plan.bound i p
  have addr:=plan.dir.slots.addr
  unfold nextBit
  rw [addr _ h,addr _ small]
  change _ = code ((a.s.reorient d).g.role i)
  by_cases e : i=d
  · subst i;simp only [Book.reorient,ne_eq,not_true_eq_false,and_false,ite_false];rfl
  rw [ite_eq_right e]
  by_cases b : a.s.g.block i=a.s.g.block d
  · obtain ⟨inside,eq⟩:=agree i p b e
    simp only [b,row _ h inside,Book.reorient,eq,ne_eq,e,not_false_eq_true,and_true]
    by_cases l : i∈routes k <;> simp [l,PortClockShift.code]
  have z : owner (mark u.n R) (physical u.n) (a.s.g.block i) ≠
      owner (mark u.n R) (physical u.n) (a.s.g.block d) := by unfold owner;omega
  simp only [ite_eq_right z,Book.reorient,ite_eq_right b]
  exact plan.words _ p

def cmd := setup ;;ₚ stripe

theorem run (sc : Scalars P) (plan : Plan t u R x rr a) (wide : 128≤header t)
    (hooks : Hooks x u.n R w routes) (reg : x.index (R+298*physical u.n)=vault u.n R)
    (root : x.index 12=mark u.n R) (picked : x.index 22=d) (small : d<physical u.n)
    (key : k∈w.cs) (id : d=bud w k)
    (agree : ∀i∈a.shelf.axes,a.s.g.block i=a.s.g.block d→i≠d→
      w.sets k i=true ∧ (a.s.candidate i=true ↔ i∈routes k)) (r : Nat) :
    ∃ y,Runs sc u cmd x y (114*physical u.n+20) ∧ Frame x y u.n R ∧ Words u.n R y (a.swing d r) := by
  have low : 128≤R:=by have := PortScanArena.below t u;have := plan.arena.above;omega
  have positive : 0<u.n:=by unfold physical at small;omega
  have upper := (PortGauge.Trim.Yard.Files.space positive (Nat.zero_le _) R).upper
  have lo : 49≤mark u.n R:=by unfold mark;omega
  have high : mark u.n R≤vault u.n R:=by unfold mark;omega
  have claimed : x.index (mark u.n R+42*physical u.n)=vault u.n R:=by
    rw [show mark u.n R+42*physical u.n=R+298*physical u.n by unfold mark;omega,reg]
  obtain ⟨v,r₀,p,ready⟩:=setupRun sc u plan.size root picked lo small claimed high
  let S:=x.index (handle u.n R+d)
  have floor : depot u.n R≤S:=by unfold S;rw [id];exact (hooks _ key).1
  have row : ∀i<physical u.n,w.sets k i=true→x.index (S+i)=(decide (i∈routes k)).toNat:=by
    unfold S;rw [id];exact (hooks _ key).2.2
  rw [show mark u.n R+24*physical u.n=bank u.n R by unfold mark bank;omega] at ready
  have b : bank u.n R+physical u.n≤S:=by unfold depot at floor;unfold bank;omega
  obtain ⟨y,r₁,written⟩:=stripeRun sc u ready ⟨lo,by unfold mark bank;omega,b⟩
  refine ⟨_,(r₀.seq r₁).mono (by omega),⟨fun i g f c=>(written.same i f c).trans
    (p.same i g f),written.field.trans p.field,written.val.trans p.val,written.res.trans p.res⟩,?_⟩
  intro i m
  change i∈a.shelf.axes at m
  have g:=written.output _ (plan.bound _ m)
  change y.index _=nextBit v _ _ S (x.index (slot (mark u.n R) d)) d i at g
  have h : 49≤bank u.n R:=by unfold bank;omega
  rw [nextBit,p.same (slot _ i) (by unfold slot;omega) (by unfold slot;omega),
    p.same (S+i) (by omega) (by omega),p.same (bank u.n R+i) (by omega) (by omega)] at g
  exact g.trans (bit plan small agree row r m)

#print axioms Frame.keep
#print axioms bit
#print axioms run

end PortSwing
