import PortWordFold
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Stock all exposed ports, including dormant ports which may wake
with either sign. Every saved collar pays its incidences by a real
ground label. -/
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


def InPlay (a : Desk F P) (i : Nat) :=
  a.s.candidate i=true ∨ (i∈a.shelf.axes ∧ a.s.g.role i=.idle)

def WordStock (u : Input F P) (s : Frontline F P) (w : Books P)
    (xs : Nat→List Nat) :=
  ∀ i b,InPlay s.desk i → s.mark (s.desk.s.g.block i)=some b → i≠b →
    Ward u s.desk w i b (xs i) ∧ Occupies u w (b::xs i)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Occupies.permuted (p : Occupies u w L) (e : L.Perm H) : Occupies u w H := by
  intro i m
  obtain ⟨j,mj,q,t⟩ := p i (e.mem_iff.mpr m)
  exact ⟨j,e.mem_iff.mp mj,q,t⟩

namespace WordStock
omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] [DecidableEq F] [DecidableLE P] in
theorem empty (net : Ports s.desk s.mark w) (e : w.cs=[]) : WordStock u s w xs := by
  intro i b _ m
  obtain ⟨j,mj,_⟩ := net.top _ _ m
  rw [e] at mj
  contradiction

variable (p : WordStock u s w xs)
include p

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] [DecidableEq F] [DecidableLE P] in
theorem words : WordReserve u s w xs :=
  fun _ _ ci mb ne=>(p _ _ (.inl ci) mb ne).1

variable (h : Station sc u s w)
include h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem occupies (q : Strip s xs i L) (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Occupies u w L := by
  cases q with
  | bare mb eq =>
    subst L
    intro j m
    refine ⟨j,m,?_,fun _ _ e=>e⟩
    have v := h.armed.ready.live
    have gate := v.book.entrance si pr
    rcases List.mem_cons.mp m with rfl|m
    · exact h.barePoint si mb (v.bound _ gate.1) gate.2
    obtain rfl := List.mem_singleton.mp m
    exact h.barePoint si mb (v.live si) rfl
  | word b j mb cj ne key perm =>
    exact (p j b (.inl cj) ((congrArg s.mark key).trans mb) ne).2.permuted perm

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem ordinal (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Occupies u w ((signedNotes s.desk s.mark xs).I i++(signedNotes s.desk s.mark xs).J i) := by
  have m := p.occupies h (h.strip xs si pr (h.armed.ready.live.book.candidate si)) si pr
  simpa only [stripFor,Branch.inletFor,si,true_or,↓reduceIte] using m

omit [DecidableEq P] in
theorem load (ci : s.desk.s.candidate i=true)
    (q : Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c L) :
    Occupies u w (L.flatMap (stripFor s.desk (signedNotes s.desk s.mark xs) i)) := by
  apply Occupies.flat
  intro j mj
  have a := q.all j mj
  obtain ⟨r,pr⟩ := a.parent
  exact p.occupies h (h.strip xs a.live pr ci) a.live pr

end WordStock

omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem splitPlay (plan : s.desk.s.Plan c t b) (st : s.desk.s.before c=some r)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (on : InPlay (bindWord s c t b).desk i)
    (tag : (bindWord s c t b).mark ((bindWord s c t b).desk.s.g.block i)=some j)
    (ne : i≠j) :
    (s.desk.s.keep c i ∧ b=j) ∨
    (InPlay s.desk i ∧ s.desk.s.g.block i∉c.keys s.desk.s.g.block ∧
      s.mark (s.desk.s.g.block i)=some j) := by
  rcases on with active|⟨m,idle⟩
  · exact (splitFold plan st active tag ne).imp_right
      (fun z=>⟨.inl z.1,z.2⟩)
  obtain ⟨old,live,off,eq⟩ := Desk.LiveState.idleOrigin fr m idle
  change Desk.Response.fuse.next s.desk c b s.mark ((s.desk.clip c t b).s.g.block i)=some j at tag
  rw [eq] at tag
  simp only [Desk.Response.next,if_neg (plan.away off),if_neg off] at tag
  exact .inr ⟨.inr ⟨old,live⟩,off,tag⟩

theorem WordStock.folded (p : WordStock u s w xs) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    WordStock u (bindWord s c t b) (w.folder s.desk c t b)
      (signedInscribe s.desk s.mark c t xs) := by
  have v := h.armed.ready.live
  obtain ⟨r,st⟩ := h.plain.normal v fork (v.found hit).2.2
  have plan := v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  intro i j ci tag ne
  rcases splitPlay plan st fr ci tag ne with ⟨keep,rfl⟩|⟨old,off,key⟩
  · rw [signedInscribe,if_pos (show s.desk.s.g.block i∈c.keys s.desk.s.g.block from keep.2.1)]
    obtain ⟨roll,q⟩ := p.words.weave h top period hit fork st keep
    exact ⟨q.inside h.escrow h.armed.ready.table v (units:=v.family) rfl fork st fr,
      (p.load h keep.1 roll).inner h.escrow.toNetwork st fr q.target
        (fun j m=>decide_eq_true (.inr ⟨q.axis m,q.mask j m⟩))⟩
  rw [signedInscribe,if_neg off]
  obtain ⟨q,d⟩ := p i j old key ne
  refine ⟨q.outside h.escrow.toNetwork h.armed.ready.table st fr off key,?_⟩
  have zc := h.escrow.marks _ _ key
  apply d.outer st fr
  · intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · exact zc.1
    exact q.axis m
  intro j mj
  rcases List.mem_cons.mp mj with rfl|m
  · rw [zc.2.1];exact off
  exact fun yes=>off ((q.group j m) ▸ yes)

#print axioms splitPlay
#print axioms WordStock.ordinal
#print axioms WordStock.folded
end PortChart.Exit

