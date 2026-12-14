import PortScrubInk

/-! Pass one gives constant-time access to every predecessor label, its
activity orientation and its owner's donor. It changes no persistent field. -/
namespace PortScrub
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
def beginPaint : List Atom :=
  [.lit 10 0,.lit 11 0,.mov 17 16,.mov 18 28,.inc 18,.lit 22 1,.lit 23 3]
def paint := block beginPaint ;;ₚ loop (.le 1 10) ink

structure Marks (N T A k : Nat) (x y : Ctrl F P) : Prop where
  origin : y.index 16=workBase T N
  root : y.index 28=T
  step : y.index 10=k
  roster : y.index 12=A+k
  ptr : y.index 17=cell (workBase T N) k
  dst : y.index 18=slot T k+1
  ownerAt : y.index 19=owner T N k
  tag : y.index 20=tags T N+k
  role : y.index 21=roles T N+k
  zero : y.index 11=0
  one : y.index 22=1
  three : y.index 23=3
  sign : ∀ i,i<k→y.index (owner T N i)=x.index (tags T N+i)
  addr : ∀ i,i<k→y.index (slot T i+1)=cell (workBase T N) i
  name : ∀ i,i<k→y.index (cell (workBase T N) i+1)=i
  tint : ∀ i,i<k→y.index (cell (workBase T N) i+3)=
    color (x.index (A+i)) (x.index (roles T N+i))
  keep : ∀ i,i<10 ∨ 36<i → (∀ j,j<k→ i≠slot T j+1 ∧ i≠owner T N j) →
    i<workBase T N ∨ cell (workBase T N) k≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Marks.lower (h : Marks N T A k x y) (_r : Range N T A) (hi : k≤N)
    (i : Nat) (lo : i<10 ∨ 36<i)
    (out : i<T ∨ T+6*N≤i ∧ i<workBase T N) : y.index i=x.index i := by
  refine h.keep i lo ?_ (by unfold workBase at *;omega)
  intro j hj
  unfold slot owner
  omega

theorem Marks.next (h : Marks N T A k x y) (r : Range N T A) (hi : k<N)
    (m : Inked y z) : Marks N T A (k+1) x z := by
  have lower := r.low
  have upper := r.high
  have fix := m.keep
  rw [h.ownerAt,h.dst,h.ptr] at fix
  have low (i : Nat) (l : i=11 ∨ i=16 ∨ i=22 ∨ i=23 ∨ i=28) : z.index i=y.index i := by
    apply fix <;> try omega
    all_goals (try unfold slot);(try unfold owner);(try unfold cell);(try unfold workBase);omega
  refine ⟨(low _ (by decide)).trans h.origin,(low _ (by decide)).trans h.root,
    m.step.trans (by rw [h.step]),m.roster.trans (by rw [h.roster,Nat.add_assoc]),
    m.ptr.trans (by rw [h.ptr];unfold cell;omega),m.dst.trans (by rw [h.dst];unfold slot;omega),
    m.owner.trans (by rw [h.ownerAt];unfold owner;omega),m.tag.trans (by rw [h.tag,Nat.add_assoc]),
    m.role.trans (by rw [h.role,Nat.add_assoc]),(low _ (by decide)).trans h.zero,
    (low _ (by decide)).trans h.one,(low _ (by decide)).trans h.three,?_,?_,?_,?_,?_,
    m.field.trans h.field,m.val.trans h.val,m.res.trans h.res⟩
  · intro i ix
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ix) with l|rfl
    · refine (fix _ ?_ ?_ ?_ ?_ ?_).trans (h.sign i l)
      all_goals (try unfold slot);(try unfold owner);(try unfold cell);(try unfold workBase);omega
    rw [←h.ownerAt,m.a,h.tag]
    exact h.lower r (by omega) _ (by unfold tags;omega) (by unfold tags workBase;omega)
  · intro i ix
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ix) with l|rfl
    · refine (fix _ ?_ ?_ ?_ ?_ ?_).trans (h.addr i l)
      all_goals (try unfold slot);(try unfold owner);(try unfold cell);(try unfold workBase);omega
    rw [←h.dst,m.b,h.ptr]
  · intro i ix
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ix) with l|rfl
    · refine (fix _ ?_ ?_ ?_ ?_ ?_).trans (h.name i l)
      all_goals (try unfold slot);(try unfold owner);(try unfold cell);(try unfold workBase);omega
    rw [←h.ptr,m.c,h.step]
  · intro i ix
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ix) with l|rfl
    · refine (fix _ ?_ ?_ ?_ ?_ ?_).trans (h.tint i l)
      all_goals (try unfold slot);(try unfold owner);(try unfold cell);(try unfold workBase);omega
    rw [←h.ptr,m.d,h.roster,h.role,
      h.lower r (by omega) (A+i) (by omega) (by omega),
      h.lower r (by omega) (roles T N+i) (by unfold roles;omega) (by unfold roles workBase;omega)]
  intro i lo out zone
  refine (fix i (by omega) (out k (by omega)).2 (out k (by omega)).1 ?_ ?_).trans
    (h.keep i lo (fun _ l=>out _ (by omega)) ?_)
  all_goals unfold cell at zone ⊢;omega
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem paintRun (sc : Scalars P) (u : Input F P) (r : Range N T A)
    (s : Start N T A x) : ∃ y,Runs sc u paint x y (41*N+8) ∧ Marks N T A N x y := by
  have l := r.low
  have up := r.high
  have base : Marks N T A 0 x (after sc x beginPaint) := by
    refine ⟨s.work,s.root,rfl,s.archive,s.work,?_,s.owners,s.labels,s.roles,rfl,rfl,rfl,
      fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,fun _ h=>by omega,?_,rfl,rfl,rfl⟩
    · change x.index 28+1=T+1
      rw [s.root]
    intro i lo _ _
    simp only [beginPaint,after,act]
    repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,g,m⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 10)
    (body:=ink) (k:=39) (fun i y=>Marks N T A i x y) base
    (fun i a y h=>by
      obtain ⟨z,run,p⟩ := inkRun sc u y (by rw [h.dst];unfold slot;omega)
        (by rw [h.dst,h.ownerAt];unfold slot owner;omega)
        (by rw [h.ownerAt,h.ptr];unfold owner cell workBase;omega)
        (by rw [h.roster];omega) (by rw [h.tag];unfold tags;omega)
        (by rw [h.role];unfold roles;omega) h.zero h.one h.three
      refine ⟨?_,z,run,h.next r a p⟩
      rw [test,h.step,h.lower r (by omega) _ (by decide) (by omega),s.size];omega)
    (fun _ h=>by
      rw [test,h.step,h.lower r (by omega) _ (by decide) (by omega),s.size];omega)
  exact ⟨y,((straight sc u x beginPaint).seq g).mono (by change 7+_≤_;omega),m⟩

#print axioms Marks.lower
#print axioms Marks.next
#print axioms paintRun

end PortScrub
