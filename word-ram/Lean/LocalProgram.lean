import LocalGrowth
/-! Composition of concrete local programs, and the structural
ordering for processing an innermost touched parent. -/
namespace LocalProgram
open Lean.Grind ParityBud ParityCode RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan RebuildSelect
  RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory RebuildProgram
  LocalMarks LocalDiscover LocalPick LocalGrowth

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  [DecidableEq F] [DecidableEq P] [DecidableLE P]
  {s : State F P} {rs : List Nat} {H k r y : Nat} {d : Scores} {sc : Scalars P}

def append : {s : State F P} → {rs : List Nat} → (p : Program sc s rs) →
    Program sc p.finish p.queue → Program sc s rs
  | _,_,.done _ _,q => q
  | _,_,.cons c order tail,q => .cons c order (append tail q)

theorem combined (p : Program sc s rs) (q : Program sc p.finish p.queue) :
    (append p q).finish = q.finish ∧ (append p q).queue = q.queue ∧
      (append p q).log = p.log ++ q.log := by
  induction p with
  | done => exact ⟨rfl,rfl,rfl⟩
  | cons c order tail ih =>
    obtain ⟨a,b,t⟩ := ih q
    exact ⟨a,b,congrArg (List.cons _) t⟩

theorem growthOnly (p : Program sc s rs) (g : ∀ e ∈ p.log, repairOnly e) :
    p.queue = rs ∧ p.finish.w = s.w ∧ p.finish.p = s.p ∧ p.finish.cs = s.cs := by
  induction p with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons c order tail ih =>
    have a := g _ List.mem_cons_self
    have t := ih (fun e m => g _ (List.mem_cons_of_mem _ m))
    cases c with
    | graft => exact t
    | birth | retire | pay => exact False.elim a

omit [DecidableEq F] [DecidableEq P] [DecidableLE P] in
theorem protectsChild (w : Work s rs H d) (m : k ∈ children s.w H)
    (J : Nat) (p : J ∈ rs) : k ≠ J ∧ Nested s.w.S k J := by
  have l := layer w
  have low := RebuildGraft.trans (w.first J p) (l.proper _ m) (l.known m) l.root
  refine ⟨?_,low⟩
  intro eq
  subst J
  rcases low with a|a
  · exact a.1 rfl
  have t := (sides (l.known m)).1
  exact Bool.false_ne_true ((a _ t).symm.trans t)

omit [DecidableEq F] [DecidableEq P] [DecidableLE P] in
theorem notQueued (w : Work s rs H d) (m : k ∈ children s.w H) : k ∉ rs :=
  fun p => (protectsChild w m _ p).1 rfl

theorem retireChild (w : Work s rs H d) (m : k ∈ children s.w H) (z : s.p.q k = 0) :
    (Cmd.retire (rs:=rs) k ((layer w).known m) z).Order sc := by
  intro J p
  exact protectsChild w m J (List.mem_of_mem_erase p)

theorem retireRoot (w : Work s rs H d) (nd : rs.Nodup) (z : s.p.q H = 0) :
    (Cmd.retire (rs:=rs) H (w.active.pending _ w.queued).1 z).Order sc := by
  intro J p
  obtain ⟨ne,m⟩ := nd.mem_erase_iff.mp p
  refine ⟨ne.symm,?_⟩
  exact (w.first J m).imp_left (fun l => ⟨ne.symm,l⟩)

inductive Verdict (s : State F P) (rs : List Nat) (H : Nat) where
  | finished (free : H ∉ rs) (retired : H ∉ s.w.keys)
  | meet (d : Scores) (r y : Nat) (work : Work s rs H d)
      (edge : Reached s H d r y) (positive : sign s.w H d y = 1)

structure Result (sc : Scalars P) (s : State F P) (rs : List Nat) (H : Nat) where
  program : Program sc s rs
  outcome : Verdict program.finish program.queue H

def prepend (p : Program sc s rs) (q : Result sc p.finish p.queue H) :
    Result sc s rs H := by
  refine ⟨append p q.program,?_⟩
  obtain ⟨x,y,_⟩ := combined p q.program
  rw [x,y]
  exact q.outcome

def before (c : Cmd s rs) (order : c.Order sc)
    (q : Result sc (c.perform sc) c.remaining H) : Result sc s rs H :=
  ⟨.cons c order q.program,q.outcome⟩

#print axioms combined
#print axioms growthOnly
#print axioms protectsChild
#print axioms notQueued
#print axioms retireChild
#print axioms retireRoot

end LocalProgram
