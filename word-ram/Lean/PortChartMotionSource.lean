import PortChartMotionJourney

/-! Tracking actual unmatched real lines. The claim is a consequence of endpoint orientation, single-port projection and the fork predecessor arrays; no forest reachability oracle is needed. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

open ParitySenderTrack (Way)

def Free (u : Input F P) (a : Desk F P) (mark : Nat→Option Nat) : Prop :=
  ∀ e∈graph u,single a.shelf.B e=true→mark (a.s.g.block e.1)=none

namespace Network
variable (h : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (o : a.Oriented)
include h g o
omit [IntModule P] [LE P] [DecidableLE P] in
theorem flag (m : i∈ends (graph u)) : decide (i∈a.shelf.B)=a.s.g.pos i := by
  have old := g.part.mem_iff.mp m
  have no : i∉a.shelf.D := by
    intro inside
    have sep := (List.nodup_append.mp (h.layout.order.nodup_iff.mp g.sparse.1)).2.2
    have d : i∈ends w.ds := by
      apply (split_dummy w.ds).mem_iff.mp
      rw [←h.layout.1];exact List.mem_append_left _ inside
    exact sep _ old _ d rfl
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,←rowBit o (Desk.realAxis old),ForestLine.Executable.Shelf.rows,
    List.mem_append]
  exact ⟨Or.inl,fun m=>m.resolve_right no⟩

omit [IntModule P] [LE P] [DecidableLE P] in
theorem single_iff {e : Nat × Nat} (m : e∈graph u) :
    single a.shelf.B e=true ↔ a.s.g.pos e.1≠a.s.g.pos e.2 := by
  obtain ⟨l,r⟩ := bothEnds m
  rw [single,h.flag g o l,h.flag g o r]
  cases a.s.g.pos e.1 <;> cases a.s.g.pos e.2 <;> decide

omit [IntModule P] [LE P] [DecidableLE P] in
theorem sourceRole {e : Nat × Nat} (p : Plain u a mark) (f : Free u a mark)
    (m : e∈graph u) (one : single a.shelf.B e=true) :
    a.s.g.role e.1=.plus ∧ a.s.g.role e.2=.plus ∧ a.s.prev (a.s.g.block e.1)=none := by
  have ne := (h.single_iff g o m).mp one
  have info := (p.align _ m (f _ m one)).resolve_left (fun q=>ne q.1)
  exact ⟨info.2.1,info.2.2.1,info.2.2.2.1⟩
end Network

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem behindWay {v : ParityUnits.Units a.s.g Nat} {xs : List Nat}
    (f : Way v i xs j) (m : k∈xs) : v.prev (a.s.g.block k)≠none := by
  induction f with
  | last => contradiction
  | next _ e _ ih =>
    rcases List.mem_cons.mp m with m|m
    · subst k;rw [e];exact Option.some_ne_none _
    exact ih m

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem offRoot {v : ParityUnits.Units a.s.g Nat} (f : Fork v i j c)
    (prev : v.prev=a.s.prev) (stem : a.s.before c=some r)
    (root : a.s.prev k=none) : ¬a.s.activeKey c k := by
  have tail : k∉(c.xs++c.ys.reverse).map a.s.g.block := by
    intro m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    rw [←prev] at root
    rcases List.mem_append.mp h with l|right
    · exact behindWay (a:=a) f.left l root
    exact behindWay (a:=a) f.right (List.mem_reverse.mp right) root
  unfold Book.activeKey Cutout.keys
  by_cases eq : c.i=c.j
  · simpa only [ite_eq_left eq] using tail
  simp only [ite_eq_right eq,List.mem_cons]
  simp only [Book.before,Cutout.parent,ite_eq_right eq] at stem
  exact _root_.not_or.mpr ⟨fun e=>by rw [e,stem] at root;contradiction,tail⟩

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] [DecidableLE P] in
theorem Free.fold (old : Free u a mark) (v : a.LiveState sc) (h : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (o : a.Oriented)
    (p : Plain u a mark) (f : Fork v.family i j c) (hit : Touch a.shelf.M i j)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    Free u (a.clip c t b) (Response.fuse.next a c b mark) := by
  intro e m one
  have first : (a.clip c t b).shelf.B=a.shelf.B := (a.shelf.basis _).1
  rw [first] at one
  have root := (h.sourceRole g o p old m one).2.2
  obtain ⟨r,stem⟩ := p.normal v f hit
  have avoid := offRoot (a:=a) f rfl stem root
  have plan := v.book.plan (b:=v.family) rfl rfl f (v.free fresh)
  have mi := (h.realAxes g m).1
  rw [(Band.untouched (mark:=mark) fresh plan mi avoid).1,Band.retained plan avoid]
  exact old _ m one

theorem Station.freeJoin (h : Station sc u s w) (old : Free u s.desk s.mark)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    Free u (s.joining i j).desk (s.joining i j).mark := by
  have r := h.armed.ready
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  change Free u ((s.desk.route s.mark c).apply s.desk c t (t+1))
    ((s.desk.route s.mark c).next s.desk c (t+1) s.mark)
  cases s.desk.route s.mark c with
  | scrub | swing => exact old
  | fuse =>
    exact old.fold r.live h.escrow.toNetwork r.table r.side h.plain
      (r.live.forkRead hit same) (r.live.found hit).2.2 (s.desk.fresh _)

theorem Station.freeNext (h : Station sc u s w) (old : Free u s.desk s.mark)
    (e : s.next=some z) : Free u z.desk z.mark := by
  unfold Frontline.next at e
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z;exact old
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z;exact h.freeJoin old m same
    simp [same] at e

theorem Journey.free (q : Journey sc u s w z u₁) (base : Free u s.desk s.mark) :
    Free u z.desk z.mark := by
  induction q with
  | refl _ _ | move => exact base
  | zero old step => exact old.freeNext base step
  | trans _ _ l r => exact r (l base)

#print axioms Network.sourceRole
#print axioms Journey.free
end Exit
end PortChart
