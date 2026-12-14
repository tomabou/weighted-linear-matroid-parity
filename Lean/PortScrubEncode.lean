import PortScrubStamp

/-! Second bounded sweep. No implicit traversal of the parent forest is
part of the RAM cost: one constant-size pointer transfer per raw label. -/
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

def beginStamp : List Atom :=
  [.lit 10 0,.lit 11 0,.mov 17 16,.mov 18 28,.lit 22 1]
def encodeAll := block beginStamp ;;ₚ loop (.le 1 10) stamp

structure Printed (N T M k : Nat) (x y : Ctrl F P) (f : Frontline F P) : Prop where
  frame : Surround N T x y
  map : Map N T M y f
  printed : ∀ j,j<k→y.index (cell M j)=address f M j ∧ y.index (cell M j+2)=f.desk.s.entry j
  root : y.index 28=T
  work : y.index 16=M
  size : y.index 1=N
  step : y.index 10=k
  ptr : y.index 17=cell M k
  src : y.index 18=slot T k
  zero : y.index 11=0
  one : y.index 22=1

theorem Map.copy (m : Map N T M x f)
    (dir : ∀ j,T≤j→j<T+6*N→y.index j=x.index j)
    (name : ∀ j,j<N→y.index (cell M j+1)=x.index (cell M j+1))
    (tone : ∀ j,j<N→y.index (cell M j+3)=x.index (cell M j+3)) :
    Map N T M y f := by
  refine ⟨m.bounded,?_,⟨?_,?_,?_⟩,?_,?_,fun i hi=>(name i hi).trans (m.name i hi),
    fun i hi=>(tone i hi).trans (m.tone i hi)⟩
  · exact fun i hi=>(dir _ (by unfold slot;omega) (by unfold slot;omega)).trans (m.slotAt i hi)
  · exact fun i hi=>(dir _ (by unfold owner;omega) (by unfold owner;omega)).trans (m.ownerAt.prev i hi)
  · exact fun i hi=>(dir _ (by unfold owner;omega) (by unfold owner;omega)).trans (m.ownerAt.gate i hi)
  · exact fun i hi=>(dir _ (by unfold owner;omega) (by unfold owner;omega)).trans (m.ownerAt.name i hi)
  · exact fun i hi=>(dir _ (by unfold owner;omega) (by unfold owner;omega)).trans (m.signedAt i hi)
  exact fun i hi=>(dir _ (by unfold slot;omega) (by unfold slot;omega)).trans (m.loc i hi)

theorem Printed.next (h : Printed N T (workBase T N) k x y f)
    (lo : 64≤T) (hi : k<N) (e : Stamped y z (workBase T N) k f) :
    Printed N T (workBase T N) (k+1) x z f := by
  let M := workBase T N
  have den : T+6*N≤cell M k := by unfold M cell workBase;omega
  have top : cell M k+2<stop M N := by unfold cell stop;omega
  have fixed (j : Nat) (l : j<10 ∨ j=11 ∨ j=16 ∨ j=22 ∨ j=28) : z.index j=y.index j :=
    e.keep _ (by omega) (by change j≠cell M k;omega) (by change j≠cell M k+2;omega)
  refine ⟨h.frame.trans ⟨?_,e.field,e.val,e.res⟩,h.map.copy ?_ ?_ ?_,?_,
    (fixed _ (by decide)).trans h.root,(fixed _ (by decide)).trans h.work,
    (fixed _ (by decide)).trans h.size,e.step.trans (by rw [h.step]),
    e.ptr.trans (by rw [h.ptr];unfold cell;omega),
    e.src.trans (by rw [h.src];unfold slot;omega),(fixed _ (by decide)).trans h.zero,
    (fixed _ (by decide)).trans h.one⟩
  · intro j low zone
    apply e.keep
    · omega
    all_goals unfold cell workBase;unfold stop workBase at zone;omega
  · intro j l u
    apply e.keep <;> (try unfold cell workBase) <;> omega
  · intro j _
    apply e.keep <;> unfold cell workBase <;> omega
  · intro j _
    apply e.keep <;> unfold cell workBase <;> omega
  intro j l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|rfl
  · obtain ⟨a,b⟩ := h.printed j lt
    refine ⟨(e.keep _ ?_ ?_ ?_).trans a,(e.keep _ ?_ ?_ ?_).trans b⟩
    all_goals unfold cell workBase;omega
  exact ⟨e.parent,e.gate⟩
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem encodeRun (a : Station sc u f h₀) (w : Within N f)
    (m : Map N T (workBase T N) x f) (lo : 64≤T)
    (size : x.index 1=N) (root : x.index 28=T) (base : x.index 16=workBase T N) :
    ∃ y,Runs sc u encodeAll x y (46*N+6) ∧ Printed N T (workBase T N) N x y f := by
  have high : 64≤workBase T N := by unfold workBase;omega
  have fr : Untouched x (after sc x beginStamp) 10 36 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i l
    simp only [beginStamp,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have start : Printed N T (workBase T N) 0 x (after sc x beginStamp) f := by
    refine ⟨Surround.ofLow fr,m.copy ?_ ?_ ?_,fun _ h=>by omega,root,base,size,rfl,
      base,root,rfl,rfl⟩
    · exact fun _ l _=>fr.same _ (by omega)
    · exact fun _ _=>fr.same _ (by unfold cell;omega)
    exact fun _ _=>fr.same _ (by unfold cell;omega)
  obtain ⟨y,r,p⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 10)
    (body:=stamp) (k:=44) (fun i y=>Printed N T (workBase T N) i x y f) start
    (fun i l y h=>by
      obtain ⟨z,run,d⟩ := stampRun a w h.map lo high h.src h.ptr l h.zero h.one
      refine ⟨?_,z,run,h.next lo l d⟩
      rw [test,h.step,h.size];omega)
    (fun _ h=>by rw [test,h.step,h.size];omega)
  exact ⟨y,((straight sc u x beginStamp).seq r).mono (by change 5+_≤_;omega),p⟩

theorem Printed.sheet (p : Printed N T M N x y f)
    (a : Station sc u f h₀) (w : Within N f) : Sheet N M y (deck f (order f)) := by
  refine ⟨p.map.name,?_,?_⟩
  · intro e h
    obtain ⟨eq,act⟩ := PortCue.cardMem h
    have valid := (inputDAG a w).legal _ h
    obtain ⟨b,c⟩ := p.printed _ valid.2.2
    refine ⟨b.trans (by rw [address,act]),c.trans ?_,(p.map.tone _ valid.2.2).trans (tagSide h)⟩
    exact (congrArg Cue.donor eq).symm
  intro i hi off
  rw [(p.printed i hi).1,address]
  cases e : stage f i with
  | none=>rfl
  | some j=>
    have live := a.armed.ready.live.live (stageEq.mp e).1.1
    have here := (scheduling f).2.mem_iff.mpr live
    exact False.elim (off _ (listed here e) rfl)

#print axioms Map.copy
#print axioms Printed.next
#print axioms encodeRun
#print axioms Printed.sheet

end PortScrub
