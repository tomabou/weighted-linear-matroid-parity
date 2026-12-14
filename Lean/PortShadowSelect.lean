import PortShadowPermutation
/-! Decode the rate directly from the owner's temporary mark and raw
role word; a hidden interior endpoint has rate zero. -/
namespace PortShadow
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
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)

def gate (r i c : Nat) := if r=0 ∨ r=i+1 then c else 2

def word (x : Ctrl F P) (T N i : Nat) :=
  gate (x.index (x.index (slot T i))) i (x.index (roles T N+i))

def take : List Atom :=
  [.get 10 17,.get 10 10,.get 14 12,.inc 11,.inc 12,.inc 17,.inc 17]
def freeze := block [.lit 14 2]
def filterRate := equal 10 16 (block []) (equal 10 11 (block []) freeze)
def pulseOne := block take ;;ₚ filterRate ;;ₚ changeOne

theorem filterRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (size : x.index 11=i+1) (zero : x.index 16=0) :
    ∃y,Runs sc u filterRate x y 7 ∧ Untouched x y 14 14 ∧
      y.index 14=gate (x.index 10) i (x.index 14) := by
  have skip : Runs sc u (block []) x x 0 := straight sc u x []
  by_cases a : x.index 10=x.index 16
  · exact ⟨x,(Runs.eq a skip _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
      (ite_eq_left (Or.inl (a.trans zero))).symm⟩
  by_cases b : x.index 10=x.index 11
  · exact ⟨x,(Runs.ne a (Runs.eq b skip _) _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
      (ite_eq_left (Or.inr (b.trans size))).symm⟩
  refine ⟨_,(Runs.ne a (Runs.ne b (straight sc u x [.lit 14 2]) _) _).mono (by decide),
    ⟨fun _ _=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
  exact (ite_eq_right (by omega : ¬(x.index 10=0 ∨ x.index 10=i+1))).symm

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
    (live : 49≤x.index (slot T i)) (j : x.index 11=i)
    (r : x.index 12=roles T N+i) (d : x.index 13=ptr D i)
    (one : x.index 15=1) (zero : x.index 16=0) (a : x.index 17=slot T i) :
    ∃y,Runs sc u pulseOne x y 24 ∧ One x y T N D i := by
  let v := after sc x take
  have h : v.index 11=i+1 := congrArg (·+1) j
  have g : v.index 14=x.index (roles T N+i) := by
    simp [v,take,after,act,setI,put,r,show roles T N+i≠10 by unfold roles;omega]
  have k : v.index 10=x.index (x.index (slot T i)) := by
    simp [v,take,after,act,setI,put,a,show x.index (slot T i)≠10 by omega]
  obtain ⟨z,p,m,b⟩ := filterRun sc u v h zero
  have dst : z.index 13=ptr D i := (m.same 13 (by decide)).trans d
  have l : z.index 15=1 := (m.same 15 (by decide)).trans one
  have e : z.index 16=0 := (m.same 16 (by decide)).trans zero
  have read : z.index 14=word x T N i := by rw [b,k,g];rfl
  obtain ⟨y,q,t⟩ := changeRaw sc u (PortRefresh.Raw.decode (word x T N i))
    (by rw [read]) l e (by unfold ptr at dst;omega)
  refine ⟨y,(straight sc u x take).seq (p.seq q),?_,fun j h=>(t.val j (by rw [dst];exact h)).trans
      (congrFun m.val _),t.field.trans m.field,t.result.trans m.res,
    (t.kept _ (by decide)).trans ((m.same _ (by decide)).trans h),?_,?_,
    (t.kept _ (by decide)).trans l,(t.kept _ (by decide)).trans e,?_,?_⟩
  · intro j h
    rw [t.kept _ (by omega),m.same _ (by omega)]
    simp only [v,take,after,act]; repeat rw [set_ne _ _ (by omega)]
  · rw [t.kept _ (by decide),m.same _ (by decide)]
    change x.index 12+1=_
    rw [r];omega
  · rw [t.next,dst];unfold ptr;omega
  · rw [t.kept _ (by decide),m.same _ (by decide)]
    change x.index 17+1+1=_
    rw [a];unfold slot;omega
  have s := t.step
  rw [dst] at s
  unfold PortIndexPacket.price at s
  rw [m.val] at s
  exact s

#print axioms filterRun
#print axioms oneRun

end PortShadow
