import PortSwingPass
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

structure Stripe (x y : Ctrl F P) (T B S O d i : Nat) : Prop
    extends Keep x y 28 35 B (B+i) where
  output : ∀j,j<i→y.index (B+j)=nextBit x T B S O d j

structure Room (N T B S : Nat) : Prop where
  start : 49≤T
  endSlot : T+2*N≤B
  outside : B+N≤S

theorem Stripe.next (f : Stripe x y T B S O d i) (h : Room N T B S)
    (l : i<N) (step : Keep y z 28 35 (B+i) (B+i+1)) (out : z.index (B+i)=nextBit y T B S O d i) :
    Stripe x z T B S O d (i+1) := by
  obtain ⟨a,b,c⟩:=h
  refine ⟨⟨fun j w u=>(step.same j w (by omega)).trans (f.same j w (by omega)),
    step.field.trans f.field,step.val.trans f.val,step.res.trans f.res⟩,?_⟩
  intro j k
  by_cases e:i=j
  · subst j
    have g : y.index (slot T i)=x.index (slot T i) := f.same _ (by unfold slot;omega) (by unfold slot;omega)
    rw [out,nextBit,nextBit,g,f.same (B+i) (by omega) (by omega),f.same (S+i) (by omega) (by omega)]
  exact (step.same _ (by omega) (by omega)).trans (f.output _ (by omega))

def stripe := loop (.le 1 31) scatter
theorem stripeRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T B S O d 0) (h : Room N T B S) :
    ∃y,Runs sc u stripe x y (N*16+1) ∧ Stripe x y T B S O d N := by
  let I (i : Nat) (v : Ctrl F P) := Beam v N T B S O d i ∧ Stripe x v T B S O d i
  have init : I 0 x:=⟨a,⟨Keep.refl _ _ _ _ _,fun _ l=>by omega⟩⟩
  have step (i) (l : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 31) ∧ ∃z,Runs sc u scatter y z 14 ∧ I (i+1) z := by
    have lo:=h.start
    have a₀:=h.endSlot
    have b:=h.outside
    obtain ⟨z,w,f,t,p⟩:=scatterRun sc u g.1 (by omega) (by omega)
    refine ⟨?_,z,w,t,g.2.next h l f p⟩
    rw [test,g.1.size,g.1.current];omega
  have done (y) (s : I N y) : test y (.le 1 31) := by
    rw [test,s.1.size,s.1.current];omega
  obtain ⟨y,k,_,e⟩:=iterate I init step done
  exact ⟨_,k,e⟩

structure Point (x y : Ctrl F P) (r : Nat) : Prop where
  same : ∀ i,i≠11→i≠r→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Point.step (h : PortScrub.Step x y i j k) : Point x y i :=
  ⟨fun z a b=>h.fix z b a,h.field,h.val,h.res⟩

theorem Point.trans (f : Point x y i) (g : Point y z i) : Point x z i :=
  ⟨fun _ a b=>(g.same _ a b).trans (f.same _ a b),
    g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩

theorem read (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (r : Nat) :
    ∃y,Runs sc u (block [.get r r]) x y 1 ∧ Point x y r ∧ y.index r=x.index (x.index r) :=
  ⟨setI x r (x.index (x.index r)),straight sc u x _,⟨fun _ _ e=>set_ne _ _ e,rfl,rfl,rfl⟩,set_eq _ _ _⟩

theorem plusRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (i j k : Nat) (ne : i≠j) (l : i≠11) (m : j≠11) :
    ∃y,Runs sc u (hop i j k) x y (x.index j*(k+3)+2) ∧ Point x y i ∧ y.index i=x.index i+x.index j*k := by
  refine ⟨_,hopRun sc u x i j k ne l m,⟨fun _ a b=>(set_ne _ _ a).trans (set_ne _ _ b),rfl,rfl,rfl⟩,?_⟩
  exact (set_ne _ _ l).trans (set_eq _ _ _)

#print axioms Stripe.next
#print axioms stripeRun
#print axioms Point.step
#print axioms Point.trans
#print axioms read
#print axioms plusRun

end PortSwing
