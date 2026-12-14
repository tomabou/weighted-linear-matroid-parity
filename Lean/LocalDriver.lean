import LocalPayment
/-! Deterministic next-event driver. It re-starts after every zero-negative
child retirement, re-running discovery, and stops on retirement of H or
an actual tight, inter-unit positive/positive collision. -/
namespace LocalDriver
open Lean.Grind ParityBud ParityCode RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan RebuildSelect
  RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory RebuildProgram
  RebuildEvent RebuildForced LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P] [DecidableEq F]
  [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {s : State F P} {rs : List Nat} {H k : Nat} {d : Scores} (sc : Scalars P)

def handle (w : Work s rs H d) (nd : rs.Nodup) (n : negative s H d.σ = none)
    (stop : Halt s H d) : Result sc s rs H := by
  match h : pick s H d with
  | none => exact LocalPayment.pay sc w nd n (quiet h)
  | some (r,y) =>
    have edge := found w.active.valid (layer w) w.scores h
    have yplus : sign s.w H d y = 1 := by
      rcases stop with ⟨k,z⟩|⟨_,t|⟨r',y',z,p⟩⟩
      · rw [n] at z; contradiction
      · rw [h] at t; contradiction
      rw [h] at z; cases z; exact p
    exact ⟨.done _ _,.meet d r y w edge yplus⟩

def loop (sc : Scalars P) (fuel : Nat) {s : State F P} {rs : List Nat} {H : Nat}
    (w : Work s rs H empty) (nd : rs.Nodup) (bound : s.w.keys.length ≤ fuel) :
    Result sc s rs H := by
  let st := LocalGrowth.first sc w
  obtain ⟨eqrs,eqw,_,_⟩ := growthOnly st.program st.grafts
  have nd' : st.program.queue.Nodup := by rw [eqrs]; exact nd
  apply LocalProgram.prepend st.program
  match n : negative st.program.finish H st.final.σ with
  | none => exact handle sc st.work nd' n st.stopped
  | some k =>
    have hk : k ∈ children st.program.finish.w H := List.mem_of_find?_eq_some n
    have cond := List.find?_some n
    have zero : st.program.finish.p.q k = 0 := (_root_.of_decide_eq_true cond).1
    let c : Cmd st.program.finish st.program.queue :=
      .retire k ((layer st.work).known hk) zero
    let order : c.Order sc := retireChild st.work hk zero
    have eq : c.remaining = st.program.queue := List.erase_of_not_mem (notQueued st.work hk)
    let after : Work (c.perform sc) c.remaining H empty :=
      ⟨(advanceOne sc st.work.active c order).1,st.work.numbered,by rw [eq]; exact st.work.queued,
       fun _ m => st.work.first _ (subset c m),st.work.positive,initial _ _⟩
    have less : (c.perform sc).w.keys.length < s.w.keys.length := by
      change (st.program.finish.w.keys.erase k).length < _
      have m := (layer st.work).known hk
      have pos : 0 < st.program.finish.w.keys.length := List.length_pos_of_mem m
      have len : st.program.finish.w.keys.length = s.w.keys.length := congrArg (fun a : World => a.keys.length) eqw
      rw [List.length_erase_of_mem m,len]; rw [len] at pos; exact Nat.sub_lt pos (by decide)
    cases fuel with
    | zero => omega
    | succ f => exact before c order (loop sc f after (by rw [eq]; exact nd') (by omega))
termination_by fuel

def run (w : Work s rs H empty) (nd : rs.Nodup) : Result sc s rs H :=
  loop sc s.w.keys.length w nd (Nat.le_refl _)

def Terminated (s : State F P) (rs : List Nat) (H : Nat) :=
  (H ∉ rs ∧ H ∉ s.w.keys) ∨
    ∃ d r y, Work s rs H d ∧ Reached s H d r y ∧ sign s.w H d y = 1

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem terminated (p : Result sc s rs H) : Terminated p.program.finish p.program.queue H := by
  cases p.outcome with
  | finished a b => exact .inl ⟨a,b⟩
  | meet d r y w e h => exact .inr ⟨d,r,y,w,e,h⟩

#print axioms terminated

end LocalDriver
