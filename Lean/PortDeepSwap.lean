import PortDeepRate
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

open PortShadow (Changed first each eachRun swap)

def address (V N i : Nat) := mirror V N+i

structure Flip (x y : Ctrl F P) (T N V n : Nat) : Prop where
  ix : ∀j, j<24 ∨ j=28 ∨ 29<j →
    (∀i<n,j≠owner T N i ∧ j≠address V N i) → y.index j=x.index j
  left : ∀i<n,y.index (owner T N i)=x.index (address V N i)
  right : ∀i<n,y.index (address V N i)=x.index (owner T N i)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Flip.next (m : Flip x y T N V i)
    (h : Changed y z (owner T N i) (address V N i)) (hi : i<N)
    (lo : 49≤T) (wide : T+6*N≤V) : Flip x z T N V (i+1) := by
  refine ⟨?_,?_,?_,h.field.trans m.field,h.val.trans m.val,h.res.trans m.res⟩
  · intro j c a
    rw [h.remain _ c (a i (by omega)).1 (a i (by omega)).2]
    exact m.ix j c (fun k e=>a k (by omega))
  · intro j d
    by_cases e : j=i
    · subst j
      rw [h.a,m.ix _ (by unfold address mirror;omega) (by unfold owner address mirror;intro k e;omega)]
    rw [h.remain _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner address mirror;omega),m.left _ (by omega)]
  intro j d
  by_cases e : j=i
  · subst j
    rw [h.b,m.ix _ (by unfold owner;omega) (by unfold owner address mirror;intro k e;omega)]
  rw [h.remain _ (by unfold address mirror;omega) (by unfold owner address mirror;omega)
    (by unfold address;omega),m.right _ (by omega)]

structure State (x y : Ctrl F P) (T N V i : Nat) : Prop extends Flip x y T N V i where
  addr : y.index 24=owner T N i
  ptr : y.index 25=address V N i
  count : y.index 29=i

theorem swapRaw (sc : Scalars P) (u : Input F P) (size : x.index 1=N)
    (own : x.index 19=T+2*N) (lab : x.index 20=mirror V N) (lo : 49≤T) (wide : T+6*N≤V) :
    ∃y,Runs sc u swap x y (3+(N*12+1)) ∧ Flip x y T N V N := by
  let v := after sc x first
  let I (i : Nat) (y : Ctrl F P) := State x y T N V i
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ h=>False.elim (by omega),fun _ h=>False.elim (by omega),rfl,rfl,rfl⟩,
      own,lab,rfl⟩
    intro j m _
    simp only [v,first,after,act];repeat rw [set_ne _ _ (by omega)]
  have step (i : Nat) (hi : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 29) ∧ ∃z,Runs sc u each y z 10 ∧ I (i+1) z := by
    have nn : y.index 1=N := (g.ix 1 (by decide)
      (by unfold owner address mirror;intro j l;omega)).trans size
    obtain ⟨z,q,m⟩ := eachRun sc u g.addr g.ptr (by unfold owner;omega)
      (by unfold owner address mirror;omega)
    refine ⟨by rw [test,nn,g.count];omega,z,q,g.toFlip.next m hi lo wide,
      by rw [m.left];unfold owner;omega,by rw [m.right];unfold address;omega,by rw [m.count,g.count]⟩
  have endAt (y : Ctrl F P) (g : I N y) : test y (.le 1 29) := by
    rw [test,g.ix 1 (by decide) (by unfold owner address mirror;intro j l;omega),size,g.count];exact Nat.le_refl _
  obtain ⟨y,r,e⟩ := iterate I init step endAt
  exact ⟨y,(straight sc u x first).seq r,e.toFlip⟩

#print axioms Flip.next
#print axioms swapRaw

end PortDeep
