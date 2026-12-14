import PortPulseDesk
import PortFreshPairs

/-! Receipt refinement for the executable forward sweep. The same
recursion, including the *actual* pulse and repair branches, gives both
the travel certificate and every per-call ledger increment. -/
namespace PortPulse
open Lean.Grind ParityMachine ParityCode ParityPrice
open PortChart PortChart.Exit PortChart.Exit.Sweeper
open PortChart.Exit.Potential (keys white key fresh keyIn narrow rank)
open ForestLine.Executable (Desk Fork Cutout Frontline)
open ForestLine.Executable.Desk (Response)
open PortLedger (Outside Valid created absorbed)
open PortFreshPairs (demand)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {F P : Type} {g : Nat} {s q z y : Frontline F P} {i j k r t d n p m : Nat}
    {b a : Archive}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {w v w' : Books P} {δ : Lex P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Names.check (h : Names g s b) (watch : Check sc u s w z v p) : Names g z b := by
  cases watch <;> exact h

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Names.sweep (h : Names g s b) (trail : Pass sc u w s (order s) z) : Names g z b := by
  obtain ⟨desk,mark,_,axes,_⟩ := trail.structural
  unfold Names white keys Desk.waiting Desk.domain
  rw [desk,mark,axes]
  exact h

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Names.repair (h : Names g s b) (fix : Repair sc u w s z k) : Names g z b := by
  cases fix with
  | free => exact h
  | sweep trail => exact h.sweep trail

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
def Acc (g : Nat) (s : Frontline F P) (_ : Books P) (b : Archive) := Names g s b

theorem hooks (g : Nat) (sc : Scalars P) (u : Input F P) :
    Hook sc u (receipt g) (Acc g) :=
  ⟨fun _ _ _ p _ _ _=>p,
   fun base _ _ p c step=>(Names.step p base c step).1,
   fun _ _ _ p trail=>Names.sweep p trail⟩

structure Emission (g : Nat) (s : Frontline F P) (b a : Archive) : Prop where
  before : Valid g (waiting g b.calls)
  after : Valid g (book g a.calls)
  grow : PortBirth.Grow (waiting g b.calls) (book g a.calls)
  count : a.calls.length=b.calls.length+1
  due : demand (book g a.calls)=demand (waiting g b.calls)+(if s.desk.meet.isSome then 1 else 0)

theorem Names.progress (h : Names g s b) (phase : OpenPhase sc u s w) (c : Clear s)
    (step : s.next=some z) :
    Names g z (receipt g s w b) ∧ Emission g s b (receipt g s w b) := by
  obtain ⟨after,o,e,weight⟩ := h.step phase c step
  refine ⟨after,h.ready,after.done,?_,?_,?_⟩
  · rw [e];exact grow
  · rw [e,List.length_append];rfl
  · rw [e,←weight]
    exact completed

inductive Trace (sc : Scalars P) (u : Input F P) (g : Nat) :
    Frontline F P → Books P → Archive → Frontline F P → Books P → Archive →
      Nat → Nat → Nat → Prop
  | finish (b : Archive) {s z : Frontline F P} {w v : Books P} {p : Nat}
      (watch : Check sc u s w z v p) (hit : Contact z) (pay : Names g z b) :
      Trace sc u g s w b z v b 0 p 0
  | advance {s q y r z : Frontline F P} {w v w' : Books P} {p d k n m : Nat} {b a : Archive}
      (watch : Check sc u s w q v p) (old : OpenPhase sc u q v) (ok : Clear q)
      (step : q.next=some y) (pay : Emission g q b (receipt g q v b))
      (fix : Repair sc u (v.next q) y r k)
      (rest : Trace sc u g r (v.next q) (receipt g q v b) z w' a n d m) :
      Trace sc u g s w b z w' a (n+1) (p+d) (k+m)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Trace.real (h : Trace sc u g s w b z v a n p k) :
    Travel sc u s w z v n p k ∧ a.calls.length=b.calls.length+n ∧ Names g z a := by
  induction h with
  | finish _ watch hit pay => exact ⟨.finish watch hit,rfl,pay⟩
  | advance watch old ok step pay fix _ ih =>
    exact ⟨.proceed watch old ok step fix ih.1,by rw [ih.2.1,pay.count];omega,ih.2.2⟩

theorem drive (n : Nat) (h : OpenPhase sc u s w) (c : Clear s) (data : Names g s b)
    (fuel : rank s.desk s.mark≤n) :
    let z := run sc n s w
    let e := record (receipt g) sc n s w b
    ∃ p k m, Trace sc u g s w b z.1 z.2 e m p k := by
  induction n generalizing s w b with
  | zero =>
    obtain ⟨p,watch⟩ := verify h
    obtain ⟨old,ok,eq,_,_⟩ := watch.shape h c
    rcases h.click.2 with yes|hit
    · obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp yes
      have bad := (ok.step old e).1
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq eq) fuel)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) bad))
    exact ⟨p,0,0,.finish b watch hit (data.check watch)⟩
  | succ n ih =>
    obtain ⟨p,watch⟩ := verify h
    obtain ⟨old,ok,eq,_,_⟩ := watch.shape h c
    dsimp only
    rw [run,record]
    cases e : (poll sc s w).1.next with
    | none =>
      have hit := h.click.2.resolve_left (fun bad=>by rw [e] at bad;contradiction)
      exact ⟨p,0,0,.finish b watch hit (data.check watch)⟩
    | some y =>
      obtain ⟨k,fix,h',c',drop,_,_⟩ := repair old ok e
      have need := Nat.le_of_succ_le_succ (Nat.le_trans drop (Nat.le_trans (Nat.le_of_eq eq) fuel))
      obtain ⟨mid,pay⟩ := (data.check watch).progress old ok e
      obtain ⟨d,m,l,tail⟩ := ih h' c' (mid.repair fix) need
      exact ⟨p+d,k+m,l+1,.advance watch old ok e pay fix tail⟩

#print axioms hooks
#print axioms Names.progress
#print axioms Trace.real
#print axioms drive
end PortPulse
