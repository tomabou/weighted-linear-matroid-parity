import BoardChronicleMirrorRelease
import BoardChronicleBooked
import ForestReversible
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardWalk
variable {F P : Type} {s : Log F P} {q : Tiles} {pool : Nat → Roster}
    {i j t d r : Nat} {xs:Legs} {mark:Nat→Option Nat} {c:Cutout}

structure Guarded (s:Log F P) (mark:Nat→Option Nat) : Prop where
  rev:s.Reversible mark
  cov:s.Covered
  uni:s.Uniform

theorem returned (start:s.finalStage i=false)
    (dark:∀a b,(a,b)∈xs → (cascade q pool s r xs).desk.s.g.block i =
      (cascade q pool s r xs).desk.s.g.block a → a≠(pool (q.key a)).stem) :
    (cascade q pool s r xs).finalStage i=false := by
  have chart0:=(chart (q:=q) (pool:=pool) (s:=s) (r:=r) (xs:=xs)).2.1
  rw [chart0] at dark
  clear chart0
  induction xs generalizing s r with
  | nil=>exact start
  | cons v tail ih=>
    obtain ⟨a,b⟩:=v
    let n:=s.wake (pool (q.key a)) r a
    have next:n.finalStage i=false:=by
      have e:=dark a b List.mem_cons_self
      simp [n,wake,enter,start]
      exact e
    exact ih (s:=n) (r:=b) next (fun x y m=>dark x y (List.mem_cons_of_mem _ m))

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
theorem Guarded.recut (s0:s.Guarded mark) (v:s.desk.Unsealed sc) (z:s.desk.s.Plan c t d)
    (fr:s.desk.shelf.Fresh (s.desk.tag c t d)) :
    (s.fold c t d).Guarded (Desk.Response.fuse.next s.desk c d mark) := by
  refine ⟨?_,coveredFold s0.cov,s0.uni.fold z fr⟩
  have h:=s0.rev
  intro i mi label
  change (s.desk.s.fold c t d).g.role i = .plus at mi
  change Desk.Response.fuse.next s.desk c d mark ((s.desk.s.fold c t d).g.block i) =
    some i at label
  have cand := z.oldCandidate v.book mi
  have free := z.off cand
  rw [z.oldKey cand] at label
  have ext : ¬ s.desk.s.activeKey c (s.desk.s.g.block i) := by
    intro on
    rw [(z.keyTest i).mpr on,Desk.Response.next,ite_eq_left rfl] at label
    cases h : s.desk.s.before c with
    | none => simp [h] at label
    | some r =>
      rw [h,Option.map_some] at label
      exact free.2 (Option.some.inj label).symm
  have old := ((z.plus v.book i).mp mi).resolve_left (fun m => ext m.2.1)
  have neq := z.away ext
  rw [show c.fuse s.desk.s.g.block i = s.desk.s.g.block i from ite_eq_right ext,
    Desk.Response.next,ite_eq_right neq,ite_eq_right ext] at label
  simp [fold,enter,h i old label,ext,free.1,free.2]

#print axioms returned
#print axioms Guarded.recut
end BoardCalendar.Log
