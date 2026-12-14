import PortWordWeave
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Signed ward preservation under arbitrary normal folds. This proof
accepts the actual fresh pair, not just the canonical vacant pair. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}


def signedInscribe (a : Desk F P) (mark : Nat→Option Nat) (c : Cutout) (t : Nat)
    (xs : Nat→List Nat) (i : Nat) :=
  if a.s.g.block i∈c.keys a.s.g.block then
    t :: signedSpan a (signedNotes a mark xs) c i else xs i

def bindWord (s : Frontline F P) (c : Cutout) (t b : Nat) : Frontline F P :=
  ⟨s.desk.clip c t b,Desk.Response.fuse.next s.desk c b s.mark,s.pool⟩

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem splitFold (plan : s.desk.s.Plan c t b) (st : s.desk.s.before c=some r)
    (on : (bindWord s c t b).desk.s.candidate i=true)
    (tag : (bindWord s c t b).mark ((bindWord s c t b).desk.s.g.block i)=some j)
    (ne : i≠j) :
    (s.desk.s.keep c i ∧ b=j) ∨
    (s.desk.s.candidate i=true ∧ s.desk.s.g.block i∉c.keys s.desk.s.g.block ∧
      s.mark (s.desk.s.g.block i)=some j) := by
  change (s.desk.s.fold c t b).candidate i=true at on
  change Desk.Response.fuse.next s.desk c b s.mark ((s.desk.s.fold c t b).g.block i)=some j at tag
  have diff : i≠b := by
    intro e
    subst i
    have key : (s.desk.s.fold c t b).g.block b=s.desk.s.tipKey c := by simp [Book.fold]
    rw [key,Band.put st s.mark b] at tag
    exact ne (Option.some.inj tag)
  change (if i=b then (s.desk.s.before c).isSome else s.desk.s.kept c i)=true at on
  rw [if_neg diff,Book.kept] at on
  by_cases a : s.desk.s.activeKey c (s.desk.s.g.block i)
  · rw [if_pos a] at on
    have keep : s.desk.s.keep c i := _root_.of_decide_eq_true on
    have key : (s.desk.s.fold c t b).g.block i=s.desk.s.tipKey c := by
      rw [plan.oldKey keep.1,Cutout.fuse,if_pos (show s.desk.s.g.block i∈c.keys s.desk.s.g.block from a)]
      rfl
    rw [key,Band.put st s.mark b] at tag
    exact .inl ⟨keep,Option.some.inj tag⟩
  rw [if_neg a] at on
  rw [plan.oldKey on,Cutout.fuse,if_neg (show s.desk.s.g.block i∉c.keys s.desk.s.g.block from a)] at tag
  simp only [Desk.Response.next,if_neg (plan.away a),if_neg a] at tag
  exact .inr ⟨on,a,tag⟩

theorem WordReserve.folded (p : WordReserve u s w xs) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    WordReserve u (bindWord s c t b) (w.folder s.desk c t b)
      (signedInscribe s.desk s.mark c t xs) := by
  have v := h.armed.ready.live
  obtain ⟨r,st⟩ := h.plain.normal v fork (v.found hit).2.2
  have plan := v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  intro i j ci tag ne
  rcases splitFold plan st ci tag ne with ⟨keep,rfl⟩|⟨old,off,key⟩
  · rw [signedInscribe,if_pos (show s.desk.s.g.block i∈c.keys s.desk.s.g.block from keep.2.1)]
    exact (p.weave h top period hit fork st keep).2.inside h.escrow h.armed.ready.table v
      (units:=v.family) rfl fork st fr
  rw [signedInscribe,if_neg off]
  exact (p i j old key ne).outside h.escrow.toNetwork h.armed.ready.table st fr off key

theorem WordReserve.fuseAt (p : WordReserve u s w xs) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (same : s.desk.ancestorAt x=s.desk.ancestorAt y)
    (how : s.desk.route s.mark (s.desk.indexedFork x y)=.fuse)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork x y) t b)) :
    WordReserve u (s.fuseAt x y t b) (w.fuse s x y t b)
      (signedInscribe s.desk s.mark (s.desk.indexedFork x y) t xs) := by
  have f := h.armed.ready.live.forkRead hit same
  unfold Frontline.fuseAt Books.fuse
  dsimp only
  rw [how]
  exact p.folded h top period hit f fr

#print axioms splitFold
#print axioms WordReserve.folded
#print axioms WordReserve.fuseAt
end PortChart.Exit

