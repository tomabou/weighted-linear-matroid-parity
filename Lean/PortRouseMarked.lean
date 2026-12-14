import PortRouseColor
namespace PortRouse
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {st : FiveStore.Store F} {b : Desk F P} {labels : Nat→Option Nat}
  {num past : Nat→Nat} {storage : Nat→Nat→List Nat}
open PortChart.Exit (Station Mirror Library)
open PortOwnerView (AwakeView reshape)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortScrub (atStep atRun)

def shift := PortSwing.setup ;;ₚ fill

theorem shiftRun (sc : Scalars P) (plan : Plan t u R x rr b) (wide : 128≤header t)
    (hooks : Hooks x u.n R w routes) (reg : x.index (R+298*physical u.n)=vault u.n R)
    (root : x.index 12=mark u.n R) (picked : x.index 22=d)
    (view : AwakeView f.desk b f.mark labels)
    (h : Station sc u f w) (a : Library u f w routes storage) (q : Mirror f w routes)
    (live : j∈f.desk.shelf.axes) (idle : f.desk.s.g.role j=.idle)
    (gate : x.index 107=j) (who : f.mark (f.desk.s.g.block j)=some d) (i : Nat) :
    ∃y,Runs sc u shift x y (114*physical u.n+22) ∧ PortRole.Safe u.n R x y ∧
      Words u.n R y (f.rising i j).desk := by
  obtain ⟨md,blk,stem,k,key,id,agree⟩:=marked h a q live idle who
  have apart : d∉(f.pool j).ports:=by rw [stem];exact (h.armed.ready.rest _ live idle).1.apart
  have small:=plan.bound d (by rwa [view.shelf])
  have low : 128≤R:=by have := PortScanArena.below t u;have := plan.arena.above;omega
  have positive : 0<u.n:=by unfold physical at small;omega
  have upper := (PortGauge.Trim.Yard.Files.space positive (Nat.zero_le _) R).upper
  have lo : 49≤mark u.n R:=by unfold mark;omega
  have high : mark u.n R≤vault u.n R:=by unfold mark;omega
  have claimed : x.index (mark u.n R+42*physical u.n)=vault u.n R:=by
    rw [show mark u.n R+42*physical u.n=R+298*physical u.n by unfold mark;omega,reg]
  obtain ⟨v,r₀,p,ready⟩:=PortSwing.setupRun sc u plan.size root picked lo small claimed high
  let S:=x.index (handle u.n R+d)
  have floor : depot u.n R≤S:=by unfold S;rw [id];exact (hooks _ key).1
  have row : ∀i<physical u.n,w.sets k i=true→x.index (S+i)=(decide (i∈routes k)).toNat:=by
    unfold S;rw [id];exact (hooks _ key).2.2
  rw [show mark u.n R+24*physical u.n=bank u.n R by unfold mark bank;omega] at ready
  have b : bank u.n R+physical u.n≤S:=by unfold depot at floor;unfold bank;omega
  have gateV : v.index 107=j := (p.same _ (by decide) (by decide)).trans gate
  obtain ⟨y,r₁,held,out⟩:=fillRun sc u ready ⟨lo,by unfold mark bank;omega,b⟩ gateV
  refine ⟨_,(r₀.seq r₁).mono (by omega),
    ⟨fun i g f=>(held.same i (by omega) f).trans (p.same i (by omega) (by omega)),
      held.val.trans p.val,held.field.trans p.field,held.res.trans p.res⟩,?_⟩
  intro l ml
  change l∈f.desk.shelf.axes at ml
  have g:=out _ (plan.bound l (by rwa [view.shelf]))
  change y.index _=rowBit v j _ _ S (x.index (slot (mark u.n R) d)) d l at g
  have h₀ : 49≤bank u.n R:=by unfold bank;omega
  have e : rowBit v j (mark u.n R) (bank u.n R) S (x.index (slot (mark u.n R) d)) d l =
      rowBit x j (mark u.n R) (bank u.n R) S (x.index (slot (mark u.n R) d)) d l := by
    unfold rowBit nextBit PortSwing.nextBit
    rw [p.same (slot _ l) (by unfold slot;omega) (by unfold slot;omega),
      p.same (S+l) (by omega) (by omega),p.same (bank u.n R+l) (by omega) (by omega)]
  exact g.trans (e.trans (written view plan md blk stem apart agree row ml))

#print axioms shiftRun

end PortRouse
