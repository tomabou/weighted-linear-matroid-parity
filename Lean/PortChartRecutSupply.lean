import PortChartRecutSpace
/-! Literal common arm reader. The two endpoints come either from the
ordinary branch's detector or from the ordered itinerary of a release. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}


open PortArm (address addressRun room)
open PortScanArena (location)
open PortClip (Safe safeOpening openFee)

def fromReg (hot:Bool) := if hot then 32 else 106
def toReg (hot:Bool) := if hot then 35 else 107
def opening (t:Table) (hot:Bool) :=
  block [.mov 30 (fromReg hot),.mov 31 (toReg hot)] ;;ₚ address t ;;ₚ PortArm.Stack.draw

theorem Bundle.openRun (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (hot:Bool) (v:Base t u R x s rr xs)
    (dir:Directory (mark u.n R) (physical u.n) x d.s)
    (bd:∀k∈a.shelf.axes,k<physical u.n)
    (win:(x.index (fromReg hot),x.index (toReg hot))=(i,j)) :
    ∃y,Runs sc u (opening t hot) x y (openFee u.n) ∧ Safe u R x y ∧
      Result (mark u.n R) (physical u.n) y d.s c ∧ Base t u R y s rr xs := by
  let m := setI (setI x 30 (x.index (fromReg hot))) 31 (x.index (toReg hot))
  have e : Runs sc u (block [.mov 30 (fromReg hot),.mov 31 (toReg hot)]) x m 2 := by
    cases hot <;> exact straight sc u x _
  have p : Safe u R x m :=
    ⟨fun _ a _=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩
  have pr:=safeOpening t p
  have st:=v.move pr
  obtain ⟨b₁,read,frame,next⟩:=addressRun sc st.space st.arena st.buffer.live.factors.dim
  have lo : 36<mark u.n R := by have := (room v.arena).2.1;unfold mark;omega
  have dirs:Directory (mark u.n R) (physical u.n) b₁ d.s := by
    refine dir.copy ?_
    intro l lb _
    exact (frame.keep _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have v₁ : b₁.index 30=i := (frame.keep _ (by decide)).trans
    ((set_ne _ _ (by decide)).trans ((set_eq _ _ _).trans (congrArg Prod.fst win)))
  have v₂ : b₁.index 31=j := (frame.keep _ (by decide)).trans
    ((set_eq _ _ _).trans (congrArg Prod.snd win))
  have ptr:=next.ptr
  simp only [PortArm.slot,Nat.mul_zero,Nat.add_zero] at ptr
  obtain ⟨y,w,h,res⟩:=o.draw sc u bd lo ptr next.dim dirs v₁ v₂
  have move : Safe u R m b₁ := ⟨fun _ h _=>frame.keep _ (by omega),frame.field,frame.val,frame.res⟩
  have whole:=(p.trans move).trans h
  exact ⟨y,(e.seq (read.seq w)).mono (by unfold openFee;omega),whole,res,
    v.move (safeOpening t whole)⟩

theorem preserveTags (h:Safe u R x y) (ar:Arena t u R x)
    (tags:Tagged (mark u.n R) (physical u.n) x ds) :
    Tagged (mark u.n R) (physical u.n) y ds := by
  have hi := (room ar).2.1
  exact fun _ dk=>(h.same _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank;omega)).trans (tags _ dk)


theorem supplied (sc:Scalars P) (v:Base t u R x s rr (k::xs))
    (arms:Result (mark u.n R) (physical u.n) x d.s c)
    (tags:Tagged (mark u.n R) (physical u.n) x ds) :
    ∃z,Runs sc u (PortClip.arrange t) x z (PortClip.arrangeFee u.n) ∧
      BatchFrame t u R x z ∧ Base t u R z s rr (k::xs) ∧ Prefix t u x z ∧
      z.index 24=PortRoster.Stem.encode (d.s.before c) ∧ z.index 25=d.s.mouth c ∧
      PortClip.mask t u (d.tag c (2*k) (2*k+1)).inside z ∧
      Directory (mark u.n R) (physical u.n) z (d.s.fold c (2*k) (2*k+1)) ∧
      Tagged (mark u.n R) (physical u.n) z (Response.fuse.next d c (2*k+1) ds) ∧
      Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) z := by
  have ar:=v.arena
  have hn:=Nat.lt_of_lt_of_le v.buffer.live.positive v.buffer.live.narrow
  obtain ⟨y,e,m,tag,bundle⟩:=PortArm.Donor.stageRun sc v.space
    v.stored ar v.buffer.live.factors.dim arms.arms tags arms.parent
  have f₀:=m.protected hn
  have ready:=m.marked ar arms.arms
  have vy:=v.move f₀
  have ay:=f₀.arena ar
  obtain ⟨z,g,f,marks,dir⟩:=PortArm.applyRun sc vy.space vy.stored ay vy.buffer.live.factors.dim ready
  have high := (room ar).2.2.1
  have qbase : positions t u=queueBase t u+2*physical u.n := rfl
  have lo := (room ar).2.1
  have loc := location u.n R
  have free (j : Nat) (p : PortArm.Donor.bank (mark u.n R) (physical u.n)≤j) :
      z.index j=y.index j := by
    unfold PortArm.Donor.bank at p
    exact f.keep j (by omega) (by omega) (by unfold PortArm.limit;omega)
  refine ⟨z,e.seq g,BatchFrame.compose ar hn m f,vy.move f.protected,
    (Prefix.mask (f₀.mask ar) m.val).trans (Prefix.mask (f.protected.mask ay) f.val),
    (f.arg ay _ (by decide) (by decide)).trans ((m.arg ar (by decide) (by decide) (by decide)).trans arms.parent),
    (f.arg ay _ (by decide) (by decide)).trans ((m.arg ar (by decide) (by decide) (by decide)).trans arms.gate),
    marks,dir,?_,bundle.copy (fun j l _=>free _ (by unfold PortArm.Donor.bank;unfold PortArm.Donor.head at l;omega))⟩
  exact fun j hj=>(free _ (Nat.le_add_right _ _)).trans (tag j hj)

#print axioms Bundle.openRun
#print axioms preserveTags
#print axioms supplied
end PortEpoch.Physical.Recut
