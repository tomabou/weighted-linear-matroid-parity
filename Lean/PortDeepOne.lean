import PortDeepSelect
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)

def take : List Atom :=
  [.get 10 17,.get 10 10,.get 14 12,.inc 11,.inc 17,.inc 17]
def pulseOne := block take ;;ₚ filter ;;ₚ block [.inc 12] ;;ₚ changeOne

structure One (x y : Ctrl F P) (T N D i : Nat) : Prop where
  same : ∀j,j<10 ∨ 17<j → y.index j=x.index j
  val : ∀j,j<ptr D i ∨ ptr D i+2≤j → y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result
  count : y.index 11=i+1
  role : y.index 12=roles T N+(i+1)
  dst : y.index 13=ptr D (i+1)
  one : y.index 15=1
  zero : y.index 16=0
  slotAt : y.index 17=slot T (i+1)
  step : key y (ptr D i)=ParityGuard.move (PortRefresh.Raw.decode (word x T N i))
    (key x (ptr D i)) (key x 12)

theorem oneRun (sc : Scalars P) (u : Input F P) (lo : 49≤T) (high : 16≤D)
    (live : SafeAt x T i) (j : x.index 11=i)
    (r : x.index 12=roles T N+i) (d : x.index 13=ptr D i)
    (one : x.index 15=1) (zero : x.index 16=0) (a : x.index 17=slot T i) :
    ∃y,Runs sc u pulseOne x y 31 ∧ One x y T N D i := by
  let v := after sc x take
  have h : v.index 11=i+1 := congrArg (·+1) j
  have g : v.index 14=x.index (roles T N+i) := by
    simp [v,take,after,act,setI,put,r,show roles T N+i≠10 by unfold roles;omega]
  have k : v.index 10=addressAt x T i := by
    simp [v,take,after,act,setI,put,a,addressAt,show x.index (slot T i)≠10 by have:=live.1;omega]
  have q : v.index (addressAt x T i)=x.index (addressAt x T i) := by
    have t := live.2
    simp only [v,take,after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨z,p,m,b⟩ := filterRun sc u (x:=v) one zero
  let z' := after sc z [.inc 12]
  have dst : z'.index 13=ptr D i := (m.same 13 (by decide)).trans d
  have l : z'.index 15=1 := (m.same 15 (by decide)).trans one
  have e : z'.index 16=0 := (m.same 16 (by decide)).trans zero
  have read : z'.index 14=word x T N i := by
    change z.index 14=_
    rw [b,k,g,q,show v.index 12=roles T N+i from r];rfl
  obtain ⟨y,a₁,t⟩ := changeRaw sc u (PortRefresh.Raw.decode (word x T N i))
    (by rw [read]) l e (by unfold ptr at dst;omega)
  refine ⟨y,(straight sc u x take).seq (p.seq ((straight sc u z [.inc 12]).seq a₁)),?_,
    fun j h=>(t.val j (by rw [dst];exact h)).trans (congrFun m.val _),
    t.field.trans m.field,t.result.trans m.res,
    (t.kept _ (by decide)).trans ((m.same _ (by decide)).trans h),?_,?_,
    (t.kept _ (by decide)).trans l,(t.kept _ (by decide)).trans e,?_,?_⟩
  · intro j h
    rw [t.kept _ (by omega)]
    change (after sc z [.inc 12]).index j=_
    simp only [after,act];rw [set_ne _ _ (by omega),m.same _ (by omega)]
    simp only [v,take,after,act]; repeat rw [set_ne _ _ (by omega)]
  · rw [t.kept _ (by decide)]
    change z.index 12+1=_
    rw [m.same _ (by decide),show v.index 12=roles T N+i from r];omega
  · rw [t.next,dst];unfold ptr;omega
  · rw [t.kept _ (by decide)]
    change z.index 17=_
    rw [m.same _ (by decide)]
    change x.index 17+1+1=_
    rw [a];unfold slot;omega
  have s := t.step
  rw [dst] at s
  unfold PortIndexPacket.price at s
  change _ = ParityGuard.move (PortRefresh.Raw.decode (word x T N i)) (key z (ptr D i)) (key z 12) at s
  unfold key at s
  rw [m.val] at s
  exact s

#print axioms oneRun

end PortDeep
