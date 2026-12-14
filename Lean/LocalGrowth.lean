import LocalPick
/-! Bounded deterministic discovery from blank local labels, including
physical Grafts. No user-provided instruction trace or discovery order.
The result stops exactly at a collision, an uncovered zero gate or a
closed local boundary. It does not implement the collision splice. -/
namespace LocalGrowth
open Lean.Grind ParityBud ParityCode RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan RebuildSelect
  RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory RebuildProgram
  LocalMarks LocalDiscover LocalPick

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {rs : List Nat} {H k r y : Nat} {d : Scores}

structure Work (s : State F P) (rs : List Nat) (H : Nat) (d : Scores) : Prop where
  active : Active s rs
  numbered : Numbered s.w
  queued : H ∈ rs
  first : ∀ J ∈ rs, Pending s.w H J
  positive : 0 < s.p.q H
  scores : Marked s.w H d

theorem layer (w : Work s rs H d) : Limbs s.w H (children s.w H) :=
  limbs (laminar w.active.toHealthy) (w.active.pending _ w.queued).1 w.active.occupied

theorem labelled (w : Work s rs H d) {d' : Scores} (m : Marked s.w H d') : Work s rs H d' :=
  ⟨w.active,w.numbered,w.queued,w.first,w.positive,m⟩

variable [DecidableEq F] [DecidableEq P] [DecidableLE P]

def Halt (s : State F P) (H : Nat) (d : Scores) :=
  (∃ k, negative s H d.σ = some k) ∨
  (negative s H d.σ = none ∧
    (pick s H d = none ∨ ∃ r y, pick s H d = some (r,y) ∧ sign s.w H d y = 1))

def repairOnly : Op P → Prop
  | .graft _ _ => True
  | _ => False

structure Stage (sc : Scalars P) (s : State F P) (rs : List Nat) (H fuel : Nat) where
  program : Program sc s rs
  final : Scores
  work : Work program.finish program.queue H final
  stopped : Halt program.finish H final
  length : program.log.length + budget program.finish.w H final ≤ fuel
  grafts : ∀ e ∈ program.log, repairOnly e

variable (sc : Scalars P)
def stop (w : Work s rs H d) {fuel : Nat} (z : budget s.w H d ≤ fuel)
    (finished : Halt s H d) : Stage sc s rs H fuel :=
  ⟨.done _ _,d,w,finished,by simpa [Program.log,Program.finish] using z,
    by simp [Program.log]⟩

def graftStep (m : k ∈ children s.w H)
    (w : Work s rs H d) (outside : s.w.S k r = false)
    (edge : tie s r (bud s.w k)) : Cmd s rs :=
  .graft k r ((layer w).known m) outside edge.1 edge.2

theorem legal (m : k ∈ children s.w H)
    (w : Work s rs H d) (outside : s.w.S k r = false)
    (edge : tie s r (bud s.w k)) : (graftStep m w outside edge).Order sc := by
  intro J hm
  have l := layer w
  exact RebuildGraft.trans (w.first J hm) (l.proper _ m) (l.known m) l.root

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

set_option maxRecDepth 4096 in
def stepStage (sc : Scalars P) (fuel : Nat)
    (recur : ∀ f, f < fuel → ∀ {s : State F P} {rs : List Nat} {H : Nat} {d : Scores},
      Work s rs H d → budget s.w H d ≤ f → Stage sc s rs H f)
    {s : State F P} {rs : List Nat}
    {H : Nat} {d : Scores} (w : Work s rs H d) (enough : budget s.w H d ≤ fuel) :
    Stage sc s rs H fuel := by
  match n : negative s H d.σ with
  | some k => exact stop sc w enough (.inl ⟨k,n⟩)
  | none =>
    match p : pick s H d with
    | none => exact stop sc w enough (.inr ⟨n,.inl p⟩)
    | some (r,y) =>
      by_cases plus : sign s.w H d y = 1
      · exact stop sc w enough (.inr ⟨n,.inr ⟨r,y,p,plus⟩⟩)
      have l := layer w
      have e := found w.active.valid l w.scores p
      have z := e.receive.resolve_right plus
      obtain ⟨hr,hy⟩ := inPanel w.active.valid e.edge
      match o : lookup s.w H y with
      | none =>
        have nt : y ≠ tip s.w H := by
          intro eq
          rw [eq,sign,tipRole l w.scores.bare] at z
          contradiction
        have real := lone l hy e.iy o nt
        have idle : d.a y = 0 := by
          rw [signLone l _ real o] at z
          omega
        let marks := lineMarked w.numbered l w.scores real o
        have less := lineLess (H:=H) real idle
        cases fuel with
        | zero => omega
        | succ f =>
          let rest := recur f (Nat.lt_succ_self _) (labelled w marks) (by omega)
          exact ⟨rest.program,rest.final,rest.work,rest.stopped,
            Nat.le.step rest.length,rest.grafts⟩
      | some k =>
        have m := (locate o).1
        have blank := unseen l w.scores hy o z
        have outside := (senderOut l w.scores hr m blank e.sender).1
        have less := childLess m blank
        cases fuel with
        | zero => have := less false; omega
        | succ f =>
          by_cases budHit : test s r (bud s.w k) = true
          · let tie := tested.mp budHit
            let c := graftStep m w outside tie
            let order : c.Order sc := legal sc m w outside tie
            let h := (advanceOne sc w.active c order).1
            let after : Work (c.perform sc) c.remaining H (child d k true) :=
              ⟨h,w.numbered,w.queued,w.first,w.positive,childMarked w.scores _ _⟩
            let rest := recur f (Nat.lt_succ_self _) after (by
              change budget s.w H (child d k true) ≤ f
              have := less true
              omega)
            refine ⟨.cons c order rest.program,rest.final,rest.work,rest.stopped,?_,?_⟩
            · change (rest.program.log.length + 1) + budget rest.program.finish.w H rest.final ≤ f+1
              have := rest.length
              omega
            intro op member
            rcases List.mem_cons.mp member with rfl|tail
            · exact trivial
            exact rest.grafts op tail
          let after := labelled w (childMarked w.scores k false)
          let rest := recur f (Nat.lt_succ_self _) after (by have := less false; omega)
          exact ⟨rest.program,rest.final,rest.work,rest.stopped,
            Nat.le.step rest.length,rest.grafts⟩

def stage (sc : Scalars P) (fuel : Nat) {s : State F P} {rs : List Nat}
    {H : Nat} {d : Scores} (w : Work s rs H d) (enough : budget s.w H d ≤ fuel) :
    Stage sc s rs H fuel :=
  stepStage sc fuel (fun f _ {_ _ _ _} w h => stage sc f w h) w enough
termination_by fuel

def first (sc : Scalars P) (w : Work s rs H empty) :=
  stage sc (budget s.w H empty) w (Nat.le_refl _)

#print axioms layer
#print axioms labelled
#print axioms legal

end LocalGrowth
