import WordAuditLift
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open Reopen BoardWalk ParityBud
open FiveIndexCost (depth)
variable {ts : List (Tick F P)}

def rowJob (u : Input F P) (r : Tick F P) (j : Nat) :=
  let x := r.base
  let s := x.pre.line
  let w := x.book
  let (k,δ) := r.key.getD (0,0)
  let L := (signedNotes s.desk s.mark (indexWords s w x.pages)).I (w.stalk k)
  let target := Slice.reals u w j (L.filter (w.sets j))
  let gate := s.desk.s.entry (w.stalk k)
  let W := w.tick s.desk s.mark δ
  door (depth (6*grand u)) j (w.tip j) gate W target x.routes x.line.desk.shelf.axes

theorem Trace.ran (p : Trace a D y E bs ts) (track : Tracked u x D) :
    ∀r∈ts,∃R,Tracked u r.base R ∧ Ready sc u r.base := by
  induction p with
  | done => simp
  | next _ paid issued _ ih =>
    intro r mr
    rcases List.mem_cons.mp mr with rfl|mr
    · rw [issued.whereAt]; exact ⟨_,track,by assumption⟩
    exact ih paid.next _ mr

theorem Trace.limits (p : Trace a D y E bs ts) (track : Tracked u x D) (busy : 0<x.debt u) :
    ts.length≤32*grand u ∧ (ts.flatMap Tick.units).length≤3*grand u ∧
    (ts.flatMap Tick.children).length≤3*grand u := by
  have hi := (p.driven.path.totals track busy).1
  obtain ⟨_,act⟩ := track
  have bound := act.hist.bound
  have facts := p.counts
  omega

def doors (u : Input F P) (ts : List (Tick F P)) :=
  ts.flatMap fun r=> r.children.map (rowJob u r)

def probes (xs : List (Option Nat × Nat × Nat)) := (xs.map fun z=>z.2.1).sum

/-- Charge one additional full pass for assembling the target. -/
def dense (xs : List (Option Nat × Nat × Nat)) := (xs.map fun z=>z.2.2+1).sum

theorem row_bound (r:Tick F P) (j:Nat) (st:Tracked u r.base D) (ok:Ready sc u r.base) :
    (rowJob u r j).2.1≤6*grand u*depth (6*grand u) ∧
    (rowJob u r j).2.2≤depth (6*grand u)+1 := by
  unfold rowJob
  dsimp only
  exact (actualDoor st ok j _ _ _ _).2.2

theorem sum_cap {α:Type} (f:α→Nat) (xs:List α) (bound:Nat)
    (cap:∀x∈xs,f x≤bound) : (xs.map f).sum≤xs.length*bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have small:=cap _ List.mem_cons_self
    have rest:=ih (fun b hb=>cap b (List.mem_cons_of_mem _ hb))
    omega

theorem Trace.door_cost (p:Trace a D y E bs ts) (track:Tracked u x D) (busy:0<x.debt u) :
    let d:=depth (6*grand u)
    let jobs:=doors u ts
    jobs.length≤3*grand u ∧ probes jobs≤18*(grand u*grand u)*d ∧
      dense jobs≤3*grand u*(d+2) := by
  intro d jobs
  have eq: jobs.length=(ts.flatMap Tick.children).length:=by
    unfold jobs doors
    simp [List.length_flatMap]
  have few:jobs.length≤3*grand u:=by rw [eq];exact (p.limits track busy).2.2
  have each:∀z∈jobs,z.2.1≤6*grand u*d ∧ z.2.2≤d+1:=by
    intro z hz
    obtain ⟨r,mr,got⟩:=List.mem_flatMap.mp hz
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp got
    obtain ⟨_,st,ok⟩:=p.ran track _ mr
    exact row_bound r j st ok
  refine ⟨few,?_,?_⟩
  · refine Nat.le_trans (sum_cap (fun z=>z.2.1) jobs _ (fun z hz=>(each z hz).1)) ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _ few) ?_
    rw [show 18=3*6 by decide]
    apply Nat.le_of_eq; ac_rfl
  refine Nat.le_trans (sum_cap (fun z=>z.2.2+1) jobs (d+2) (fun z hz=>Nat.succ_le_succ (each z hz).2)) ?_
  exact Nat.mul_le_mul_right _ few

#print axioms Trace.door_cost
end WordAudit
