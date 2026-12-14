import PortDeepOne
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

def rate (x : Ctrl F P) (T N i : Nat) := PortRefresh.Raw.decode (word x T N i)
def beginPulse : List Atom := [.lit 11 0,.mov 12 21,.mov 13 23,.lit 15 1,.lit 16 0,.mov 17 28]
def pulse := block beginPulse ;;ₚ loop (.le 1 11) pulseOne

structure Swept (x y : Ctrl F P) (T N D i : Nat) : Prop where
  same : ∀j,j<10 ∨ 17<j → y.index j=x.index j
  val : ∀j,j<D ∨ D+2*i≤j → y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result
  affects : ∀j<i,key y (ptr D j)=ParityGuard.move (rate x T N j)
    (key x (ptr D j)) (key x 12)

structure Wave (x y : Ctrl F P) (T N D i : Nat) : Prop extends Swept x y T N D i where
  count : y.index 11=i
  role : y.index 12=roles T N+i
  dst : y.index 13=ptr D i
  one : y.index 15=1
  zero : y.index 16=0
  slotAt : y.index 17=slot T i

theorem waveStep (sc : Scalars P) (u : Input F P) (m : Wave x y T N D i)
    (lo : 49≤T) (high : 16≤D) (live : SafeAt x T i) :
    ∃z,Runs sc u pulseOne y z 31 ∧ Wave x z T N D (i+1) := by
  have hold := m.same (slot T i) (by unfold slot;omega)
  have w := live.1
  have addr : addressAt y T i=addressAt x T i := by
    rw [addressAt,addressAt,hold,m.same _ (by omega)]
  have point : SafeAt y T i := by rw [SafeAt,hold,addr];exact live
  obtain ⟨z,p,k⟩ := oneRun sc u lo high point
    m.count m.role m.dst m.one m.zero m.slotAt
  refine ⟨z,p,⟨fun j h=>(k.same j h).trans (m.same j h),
    fun j h=>(k.val j (by unfold ptr;omega)).trans (m.val j (by omega)),
    k.field.trans m.field,k.res.trans m.res,?_⟩,k.count,k.role,k.dst,k.one,k.zero,k.slotAt⟩
  intro j e
  by_cases a : j=i
  · subst j
    have eq : word y T N i=word x T N i := by
      have d := live.2
      rw [word,word,addr,m.same (addressAt x T i) (by omega),
        m.same (roles T N+i) (by unfold roles;omega)]
    have keep (j) (a : j=ptr D i ∨ j=12) : key y j=key x j := by
      unfold key
      rw [m.val _ (by unfold ptr at a;omega),m.val _ (by unfold ptr at a;omega)]
    rw [k.step,eq,keep _ (.inl rfl),keep _ (.inr rfl)];rfl
  have old : key z (ptr D j)=key y (ptr D j) := by
    unfold key
    rw [k.val _ (by unfold ptr;omega),k.val _ (by unfold ptr;omega)]
  exact old.trans (m.affects j (by omega))

theorem pulseRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (base : x.index 28=T) (rolesAt : x.index 21=roles T N)
    (lo : 49≤T) (high : 16≤D) (old : x.index 23=D)
    (live : ∀i<N,SafeAt x T i) :
    ∃y,Runs sc u pulse x y (6+(N*33+1)) ∧ Swept x y T N D N := by
  let v := after sc x beginPulse
  let I (i : Nat) (y : Ctrl F P) := Wave x y T N D i
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ _=>rfl,rfl,rfl,fun _ h=>False.elim (by omega)⟩,rfl,
      rolesAt,old,rfl,rfl,base⟩
    intro j e
    simp only [v,beginPulse,after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,p,w⟩ := iterate (sc:=sc) (u:=u) (n:=N) (k:=31) (d:=.le 1 11)
    (body:=pulseOne) I init
    (fun i lt _ h=>⟨by rw [test,h.count,h.same _ (by decide),size];omega,
      waveStep sc u h lo high (live i lt)⟩)
    (fun _ h=>by rw [test,h.count,h.same _ (by decide),size];omega)
  exact ⟨y,(straight sc u x beginPulse).seq p,w.toSwept⟩

theorem restored (f₁ : Flip x y T N V N) (pulse : Swept y z T N D N)
    (f₂ : Flip z v T N V N) (lo : 49≤T) (up : T+6*N≤V) :
    ∀j,j<10 ∨ 29<j → v.index j=x.index j := by
  intro j h
  by_cases a : ∃i<N,j=owner T N i
  · obtain ⟨i,hi,rfl⟩ := a
    rw [f₂.left i hi,pulse.same _ (by unfold address mirror;omega),f₁.right i hi]
  by_cases b : ∃i<N,j=address V N i
  · obtain ⟨i,hi,rfl⟩ := b
    rw [f₂.right i hi,pulse.same _ (by unfold owner;omega),f₁.left i hi]
  have n : ∀i<N,j≠owner T N i ∧ j≠address V N i :=
    fun i hi=>⟨fun c=>a ⟨i,hi,c⟩,fun c=>b ⟨i,hi,c⟩⟩
  rw [f₂.ix j (by omega) n,pulse.same _ (by omega),f₁.ix j (by omega) n]

theorem Flip.slotRead (h : Flip x y T N V N) (d : Directory T N x s)
    (hi : i<N) (lo : 49≤T) (up : T+6*N≤V) : y.index (slot T i)=owner T N (s.g.block i) := by
  rw [h.ix _ (by unfold slot;omega) (by unfold slot owner address mirror;intro k l;omega)]
  exact d.slots.addr i hi

#print axioms waveStep
#print axioms pulseRun
#print axioms restored
#print axioms Flip.slotRead

end PortDeep
