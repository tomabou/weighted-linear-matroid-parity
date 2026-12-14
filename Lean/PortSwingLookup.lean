import PortSwingStripe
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

open PortScrub (atStep atRun)

def locate := ((((atStep 30 12 42 ;;ₚ block [.get 30 30]) ;;ₚ hop 30 1 13) ;;ₚ
  hop 30 22 1) ;;ₚ block [.get 30 30])

theorem locateRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (start : x.index 12=T) (picked : x.index 22=d)
    (low : 49≤T) (small : d<N) (reg : x.index (T+42*N)=V)
    (high : T≤V) :
    ∃ y, Runs sc u locate x y (65*N+9) ∧ Point x y 30 ∧
      y.index 30=x.index (V+13*N+d) := by
  obtain ⟨e,run,keep⟩:=atRun sc u x 30 12 42 (by decide) (by decide)
  have first : e.index 30=T+42*N:=by rw [keep.sum,start,size,Nat.mul_comm N]
  obtain ⟨g,r,p,k⟩:=read sc u e 30
  rw [first,keep.fix _ (by omega) (by omega),reg] at k
  have a:=(Point.step keep).trans p
  obtain ⟨b,j,q,l⟩:=plusRun sc u g 30 1 13 (by decide) (by decide) (by decide)
  rw [a.same 1 (by decide) (by decide),size] at j l
  rw [k,Nat.mul_comm N] at l
  have c:=a.trans q
  obtain ⟨v,w,f,m⟩:=plusRun sc u b 30 22 1 (by decide) (by decide) (by decide)
  rw [c.same 22 (by decide) (by decide),picked] at w m
  rw [l,Nat.mul_one] at m
  have t:=c.trans f
  obtain ⟨y,u',o,s⟩:=read sc u v 30
  rw [m,t.same _ (by omega) (by omega)] at s
  rw [size] at run
  exact ⟨y,((((run.seq r).seq j).seq w).seq u').mono (by omega),t.trans o,s⟩

def focus := (block [.mov 32 12] ;;ₚ hop 32 22 2) ;;ₚ block [.get 32 32]

theorem focusRun (sc : Scalars P) (u : Input F P)
    (start : x.index 12=T) (picked : x.index 22=d)
    (low : 49≤T) (small : d<N) :
    ∃ y,Runs sc u focus x y (5*N+4) ∧ Point x y 32 ∧
      y.index 32=x.index (slot T d) := by
  let v:=setI x 32 T
  have r : Runs sc u (block [.mov 32 12]) x v 1:=by
    have a:=straight sc u x [.mov 32 12]
    simp only [after,act,start] at a
    exact a
  have p : Point x v 32:=⟨fun _ _ b=>set_ne _ _ b,rfl,rfl,rfl⟩
  obtain ⟨z,h,a,l⟩:=plusRun sc u v 32 22 2 (by decide) (by decide) (by decide)
  rw [p.same 22 (by decide) (by decide),picked] at h l
  rw [show v.index 32=T from set_eq _ _ _,Nat.mul_comm d] at l
  have e:=p.trans a
  obtain ⟨y,j,b,o⟩:=read sc u z 32
  rw [l,e.same _ (by omega) (by omega)] at o
  exact ⟨y,((r.seq h).seq j).mono (by omega),e.trans b,o⟩

structure Local (x y : Ctrl F P) : Prop where
  same : ∀ i, i≠11 → i<28 ∨ 35<i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Local.trans (f : Local x y) (g : Local y z) : Local x z :=
  ⟨fun i a b=>(g.same i a b).trans (f.same i a b),
    g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩

theorem Point.localize (f : Point x y i) (l : 28≤i) (h : i≤35) : Local x y :=
  ⟨fun _ a _=>f.same _ a (by omega),f.field,f.val,f.res⟩

def introOps : List Atom := [.mov 28 12,.lit 31 0]
def setup := ((locate ;;ₚ focus) ;;ₚ atStep 29 12 24) ;;ₚ block introOps
theorem setupRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (start : x.index 12=T) (picked : x.index 22=d)
    (low : 49≤T) (small : d<N) (reg : x.index (T+42*N)=V)
    (high : T≤V) :
    ∃ y,Runs sc u setup x y (97*N+18) ∧ Local x y ∧
      Beam y N T (T+24*N) (x.index (V+13*N+d)) (x.index (slot T d)) d 0 := by
  obtain ⟨v,g,p,a⟩:=locateRun sc u size start picked low small reg high
  obtain ⟨b,h,e,c⟩:=focusRun sc u ((p.same _ (by decide) (by decide)).trans start)
    ((p.same _ (by decide) (by decide)).trans picked) low small
  rw [p.same _ (by unfold slot;omega) (by unfold slot;omega)] at c
  have k:=(p.localize (by decide) (by decide)).trans (e.localize (by decide) (by decide))
  obtain ⟨z,j,f⟩:=atRun sc u b 29 12 24 (by decide) (by decide)
  have dim:=(k.same _ (by decide) (by decide)).trans size
  rw [dim] at j
  have m:=k.trans ((Point.step f).localize (by decide) (by decide))
  have fin : Local z (after sc z introOps):=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i _ w
    simp only [introOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have full:=m.trans fin
  refine ⟨_,(((g.seq h).seq j).seq (straight sc u z introOps)).mono (by simp only [introOps,List.length_cons,List.length_nil];omega),
    full,(full.same _ (by decide) (by decide)).trans size,(full.same _ (by decide) (by decide)).trans picked,
    ?_,?_,?_,rfl,?_⟩
  · change z.index 12=T
    exact (m.same _ (by decide) (by decide)).trans start
  · change z.index 29=T+24*N
    rw [f.sum,k.same _ (by decide) (by decide),start,dim,Nat.mul_comm N]
  · change z.index 30=_
    rw [f.fix _ (by decide) (by decide),e.same _ (by decide) (by decide),a,Nat.add_zero]
  change z.index 32=_
  rw [f.fix _ (by decide) (by decide),c]

#print axioms locateRun
#print axioms focusRun
#print axioms Local.trans
#print axioms Point.localize
#print axioms setupRun

end PortSwing
