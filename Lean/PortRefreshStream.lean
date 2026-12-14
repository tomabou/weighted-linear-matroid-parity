import PortRefreshWrite
/-! A linear streaming pass reconstructs all endpoint block tags,
inverse names and a fresh immutable roster after arbitrary folds. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
open PortScrub (atRun atStep)
open ForestLine.Executable (Book)
variable {C : Nat} {W : Type} {s : Book W}

def begin : List Atom := [.mov 23 10,.mov 13 37,.mov 14 28,.lit 15 0,.mov 35 1,.lit 38 0]
def stream := block begin ;;ₚ loop (.le 1 15) write

structure State (N T A p C k : Nat) (x y : Ctrl F P) (s : Book W) : Prop where
  ptr : y.index 10=p+2*k
  roster : y.index 12=A+k
  tmp : y.index 13=C+k
  dirs : y.index 14=slot T k
  next : y.index 15=k
  tag : ∀ i,i<k → y.index (p+2*i)=s.g.block i+1
  raw : ∀ i,i<k → y.index (p+2*i+1)=i
  code : ∀ i,i<k → y.index (C+i)=x.index (A+i)
  head : y.index 23=p
  size : y.index 35=N
  zero : y.index 38=0
  keep : ∀ i,i<10 ∨ 18<i ∧ i≠23 ∧ i≠35 ∧ i≠38 → i<p ∨ p+2*k≤i → i<C ∨ C+k≤i →
    y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem State.read (h : State N T A p C k x y s) (l : Range N T A p C)
    (dir : Directory T N x s) (hi : k<N) :
    y.index (y.index 14)=owner T N (s.g.block k) ∧
    y.index (owner T N (s.g.block k)+3)=s.g.block k ∧ y.index (y.index 12)=x.index (A+k) := by
  obtain ⟨_,_,_,_⟩ := l
  have small := dir.slots.bounded k hi
  rw [h.dirs,h.roster]
  refine ⟨(h.keep _ ?_ ?_ ?_).trans (dir.slots.addr _ hi),
    (h.keep _ ?_ ?_ ?_).trans (dir.links.name _ small),h.keep _ ?_ ?_ ?_⟩
  all_goals try unfold slot
  all_goals try unfold owner
  all_goals omega

theorem State.succ (h : State N T A p C k x y s) (l : Range N T A p C)
    (dir : Directory T N x s) (hi : k<N) (w : Wrote y z) : State N T A p C (k+1) x z s := by
  obtain ⟨address,name,code⟩ := h.read l dir hi
  obtain ⟨_,_,_,_⟩ := l
  have p₁ := h.ptr
  have p₂ := h.tmp
  refine ⟨by rw [w.ptr,h.ptr];omega,by rw [w.roster,h.roster];omega,by rw [w.tmp,h.tmp];omega,
    by rw [w.dirs,h.dirs];unfold slot;omega,by rw [w.next,h.next],?_,?_,?_,
    (w.keep _ (by decide) (by omega) (by omega) (by omega)).trans h.head,
    (w.keep _ (by decide) (by omega) (by omega) (by omega)).trans h.size,
    (w.keep _ (by decide) (by omega) (by omega) (by omega)).trans h.zero,?_,
    w.field.trans h.field,w.val.trans h.val,w.res.trans h.res⟩
  · intro i m
    rcases Nat.lt_or_eq_of_le (show i≤k by omega) with e|rfl
    · exact (w.keep _ (by omega) (by omega) (by omega) (by omega)).trans (h.tag i e)
    rw [←p₁,w.block,address,name]
  · intro i m
    rcases Nat.lt_or_eq_of_le (show i≤k by omega) with e|rfl
    · exact (w.keep _ (by omega) (by omega) (by omega) (by omega)).trans (h.raw i e)
    rw [←p₁,w.raw,h.next]
  · intro i m
    rcases Nat.lt_or_eq_of_le (show i≤k by omega) with e|rfl
    · exact (w.keep _ (by omega) (by omega) (by omega) (by omega)).trans (h.code i e)
    rw [←p₂,w.copy,code]
  intro i lo a b
  exact (w.keep i (by omega) (by omega) (by omega) (by omega)).trans (h.keep i lo (by omega) (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem streamRun (sc : Scalars P) (u : Input F P) (l : Range N T A p C)
    (dir : Directory T N x s) (size : x.index 1=N) (ptr : x.index 10=p) (ext : x.index 12=A)
    (mark : x.index 28=T) (tmp : x.index 37=C) :
    ∃ y,Runs sc u stream x y (21*N+7) ∧ State N T A p C N x y s := by
  have base : State N T A p C 0 x (after sc x begin) s := by
    refine ⟨ptr,ext,tmp,mark,rfl,fun _ a=>by omega,fun _ a=>by omega,fun _ a=>by omega,
      ptr,size,rfl,?_,rfl,rfl,rfl⟩
    intro i lo _ _
    simp only [begin,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have dim {k : Nat} {y : Ctrl F P} (h : State N T A p C k x y s) : y.index 1=N := by
    obtain ⟨_,_,_,_⟩ := l
    exact (h.keep _ (by decide) (by omega) (by omega)).trans size
  obtain ⟨y,g,m⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 15)
    (body:=write) (k:=19) (fun i y=>State N T A p C i x y s) base
    (fun i a y h=>by
      have ad := (h.read l dir a).1
      have lo := l.start
      have left := l.low
      have top := l.high
      have sep := l.disjoint
      obtain ⟨z,run,w⟩ := writeRun sc u y (by rw [ad];unfold owner;omega)
        (by rw [h.roster];omega) (by rw [h.ptr];omega) (by rw [h.ptr,h.tmp];omega)
      refine ⟨?_,z,run,h.succ l dir a w⟩
      rw [test,h.next,dim h];omega)
    (fun _ h=>by rw [test,h.next,dim h];omega)
  exact ⟨y,((straight sc u x begin).seq g).mono (by change 6+_≤_;omega),m⟩

#print axioms State.read
#print axioms State.succ
#print axioms streamRun

end PortRefresh
