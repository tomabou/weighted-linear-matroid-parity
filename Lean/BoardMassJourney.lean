import BoardSubstantial
/-!
Closure of the local positive reserve through actual same-time steps and
arbitrary interleaved clock advances. No assumption on intermediate
reserve tests or the shape of the collision sequence.
-/
namespace PortChart.Exit.Substantial
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k t b : Nat} (old : Substantial s.desk s.mark w) (g : Station sc u s w)
include old g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    Substantial z.desk z.mark (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  change Substantial
    ((s.desk.route s.mark c).apply s.desk c t b)
    ((s.desk.route s.mark c).next s.desk c b s.mark)
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,stem⟩ := g.plain.normal v.live f (v.live.found hit).2.2
    exact old.folded net fr (v.live.book.plan (b:=v.live.family) rfl rfl f (v.live.free fr)) stem
  | scrub _ _ => exact old
  | swing _ _ _ => exact old.swing net (Desk.swingRead route)

theorem next {z : Frontline F P} (e : s.next=some z) : Substantial z.desk z.mark (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      have v := g.armed.ready
      obtain ⟨_,send,idle,tie,edge⟩ := v.live.discovered q
      exact old.rose (s:=s) (x:=i) (y:=j) g.escrow.toNetwork v.live v.rest g.armed.quiet ⟨send,idle,edge,tie⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact old.fuseAt g m same (s.desk.fresh _)
    simp [same] at e

omit g in
theorem journey {z : Frontline F P} {v : Books P} (j : Journey sc u s w z v) :
    Substantial z.desk z.mark v := by
  induction j with
  | zero h e => exact old.next h e
  | move h _ _ _ => exact old.ticked h.escrow.toNetwork _
  | refl => exact old
  | trans _ _ l r => exact r (l old)

theorem run : Substantial s.run.last.desk s.run.last.mark (w.run s) := old.journey g.journey

#print axioms journey
#print axioms run
end PortChart.Exit.Substantial

namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}

include h mk pay
theorem childPaid (hold : Substantial s.desk s.mark w) (mj : j∈w.cs.erase k)
    (old : (A).g.block (w.link j).1=(A).g.block D) :
    0<w.q j := by
  have label := (h.flag mk pay)
  obtain ⟨diff,before⟩ := h.escrow.unique.mem_erase_iff.mp mj
  refine hold j before D ((congrArg s.mark old).trans label.1) (by rw [label.2];decide) ?_
  intro clash
  exact RebuildGateGeometry.notOwn (w:=h.board.w) mk before diff
    (RebuildMove.budSlot h.board.w j) (by
      change D = bud h.board.w j at clash
      rw [←clash];exact RebuildMove.budSlot h.board.w k)

theorem substantialAfter (hold : Substantial s.desk s.mark w)
    {desk : Desk F P} {name : Nat→Option Nat} (q : SplitView h k mk desk name) :
    Substantial desk name (forgetKey w k) := by
  intro j mj d label active nested
  by_cases atCenter : (A).g.block (w.link j).1=(A).g.block D
  · exact h.childPaid mk pay hold mj atCenter
  have old : j∈w.cs := List.mem_of_mem_erase mj
  change name (desk.s.g.block (w.link j).1)=some d at label
  rw [(q.retained _ (h.escrow.axes old).1 atCenter).2] at label
  obtain ⟨axis,eq,_⟩ := h.escrow.marks _ _ label
  have away : (A).g.block d ≠ (A).g.block D := fun e=>atCenter (eq.symm.trans e)
  exact hold j old d label (fun minus=>active ((q.retained _ axis away).1.trans minus)) nested

#print axioms childPaid
#print axioms substantialAfter
end PortChart.Exit.Station
