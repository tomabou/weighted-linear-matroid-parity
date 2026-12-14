import PortShadowSwap
/-! Exact index permutation, including every owner scratch cell. -/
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

structure Flip (x y : Ctrl F P) (T N n : Nat) : Prop where
  ix : ∀j, j<24 ∨ j=28 ∨ 29<j →
    (∀i<n,j≠owner T N i ∧ j≠donor T N i) → y.index j=x.index j
  left : ∀i<n,y.index (owner T N i)=x.index (donor T N i)
  right : ∀i<n,y.index (donor T N i)=x.index (owner T N i)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Flip.start (h : Flip x y T N N) (p : Start N T A x) (lo : 49≤T) : Start N T A y := by
  have k (i : Nat) (e : i≤21 ∨ i=28) : y.index i=x.index i :=
    h.ix _ (by omega) (by unfold owner donor tags;intro j h;omega)
  exact ⟨(k _ (by decide)).trans p.size,(k _ (by decide)).trans p.archive,
    (k _ (by decide)).trans p.owners,(k _ (by decide)).trans p.labels,
    (k _ (by decide)).trans p.roles,(k _ (by decide)).trans p.root,(k _ (by decide)).trans p.work⟩

theorem Flip.next (m : Flip x y T N i)
    (h : Changed y z (owner T N i) (donor T N i)) (hi : i<N)
    (lo : 49≤T) : Flip x z T N (i+1) := by
  refine ⟨?_,?_,?_,h.field.trans m.field,h.val.trans m.val,h.res.trans m.res⟩
  · intro j c a
    rw [h.remain _ c (a i (by omega)).1 (a i (by omega)).2]
    exact m.ix j c (fun k e=>a k (by omega))
  · intro j d
    by_cases e : j=i
    · subst j
      rw [h.a,m.ix _ (by unfold donor tags;omega) (by unfold owner donor tags;intro k e;omega)]
    rw [h.remain _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner donor tags;omega),m.left _ (by omega)]
  intro j d
  by_cases e : j=i
  · subst j
    rw [h.b,m.ix _ (by unfold owner;omega) (by unfold owner donor tags;intro k e;omega)]
  rw [h.remain _ (by unfold donor tags;omega) (by unfold owner donor tags;omega)
    (by unfold donor;omega),m.right _ (by omega)]

structure State (x y : Ctrl F P) (T N i : Nat) : Prop extends Flip x y T N i where
  addr : y.index 24=owner T N i
  ptr : y.index 25=donor T N i
  count : y.index 29=i

theorem swapRaw (sc : Scalars P) (u : Input F P) (size : x.index 1=N)
    (own : x.index 19=T+2*N) (lab : x.index 20=tags T N) (lo : 49≤T) :
    ∃y,Runs sc u swap x y (3+(N*12+1)) ∧ Flip x y T N N := by
  let v := after sc x first
  let I (i : Nat) (y : Ctrl F P) := State x y T N i
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ h=>False.elim (by omega),fun _ h=>False.elim (by omega),rfl,rfl,rfl⟩,
      own,lab,rfl⟩
    intro j m _
    simp only [v,first,after,act];repeat rw [set_ne _ _ (by omega)]
  have step (i : Nat) (hi : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 29) ∧ ∃z,Runs sc u each y z 10 ∧ I (i+1) z := by
    have nn : y.index 1=N := (g.ix 1 (by decide)
      (by unfold owner donor tags;intro j l;omega)).trans size
    obtain ⟨z,q,m⟩ := eachRun sc u g.addr g.ptr (by unfold owner;omega)
      (by unfold owner donor tags;omega)
    refine ⟨by rw [test,nn,g.count];omega,z,q,g.toFlip.next m hi lo,
      by rw [m.left];unfold owner;omega,by rw [m.right];unfold donor;omega,by rw [m.count,g.count]⟩
  have endAt (y : Ctrl F P) (g : I N y) : test y (.le 1 29) := by
    rw [test,g.ix 1 (by decide) (by unfold owner donor tags;intro j l;omega),size,g.count];exact Nat.le_refl _
  obtain ⟨y,r,e⟩ := iterate I init step endAt
  exact ⟨y,(straight sc u x first).seq r,e.toFlip⟩

theorem swapRun (sc : Scalars P) (u : Input F P) (p : Start N T A x) (lo : 49≤T) :
    ∃y,Runs sc u swap x y (3+(N*12+1)) ∧ Flip x y T N N :=
  swapRaw sc u p.size p.owners p.labels lo

#print axioms Flip.start
#print axioms Flip.next
#print axioms swapRaw
#print axioms swapRun

end PortShadow
