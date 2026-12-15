import BoardWire
/-!
Partition *every* address by its new block. This includes extra roster
ports not used in traversing the arm; they are senders too in the
forward case. Recover the original global links and parent laws.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u level l : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def Log.Hit (z : Log F P) (xs : Legs) (i : Nat) :=
  ∃ y w, (y,w) ∈ xs ∧ z.desk.s.g.block i = z.desk.s.g.block y

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
include h a lay
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "U" => (s.spread b k m δ q p xs.length)
local notation "D" => (bud b.w k)

theorem still (un : ¬(Z).Hit xs i) : (U).Fixed Z i := by
  have w : (U).Within q s.offset xs := (a.named lay).ofRoute lay.layout h.route
  apply Log.fixed w
  intro l ml eq
  obtain ⟨⟨y,j⟩,mem,rfl⟩ := List.mem_map.mp ml
  apply un
  refine ⟨y,j,mem,?_⟩
  rw [(table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.1]
  exact eq.trans (w _ _ mem).symm

theorem prior (un : ¬(Z).Hit xs i) (plus : (Z).desk.s.g.role i = .plus) :
    s.desk.s.g.role i = .plus ∧ s.desk.s.g.block i ≠ s.desk.s.g.block D := by
  have old := (h.still a lay un).role.symm.trans plus
  rw [Log.splitRole] at old
  split at old
  · contradiction
  exact ⟨old,‹_›⟩

theorem wired (faces : Faces q b.M pool) (plus : (Z).desk.s.g.role i = .plus) :
    (Z).Wired ((Z).desk.s.g.block i) := by
  by_cases caseIn : (Z).Hit xs i
  · obtain ⟨x,y,member,addr⟩ := caseIn
    rw [addr]
    exact h.inner a lay faces member
  have old := h.prior a lay caseIn plus
  exact h.outer a lay old.1 old.2

theorem links (faces : Faces q b.M pool) : (Z).desk.s.Links (Z).desk.shelf.M := by
  intro i y plus parent
  exact ((h.wired a lay faces plus) y parent).2.2.2.1

theorem marked : (Z).desk.marked := by
  intro i yes
  by_cases caseIn : (Z).Hit xs i
  · obtain ⟨x,y,member,addr⟩ := caseIn
    obtain ⟨_,_,bk⟩ := Log.Packed.atLeg h.route h.placed member
    exact ⟨y,bk.exit,bk.address.symm.trans addr.symm⟩
  have old := (h.still a lay caseIn).named.symm.trans yes
  change (if s.desk.s.g.block i = s.desk.s.g.block D then false else s.desk.s.candidate i) = true at old
  split at old
  · contradiction
  next out =>
    obtain ⟨x,plus,eq⟩ := a.old.active _ old
    have away : s.desk.s.g.block x ≠ s.desk.s.g.block D := fun b => out (eq.symm.trans b)
    have info := h.exterior a lay (a.old.live plus) away
    have seen := h.exterior a lay (a.old.bound _ old) out
    exact ⟨x,info.2.1.trans plus,info.1.trans (eq.trans seen.1.symm)⟩

theorem neutral : (Z).desk.neutral := by
  intro i mi idle x plus same
  by_cases caseIn : (Z).Hit xs i
  · obtain ⟨y,w,member,addr⟩ := caseIn
    obtain ⟨_,_,bk⟩ := Log.Packed.atLeg h.route h.placed member
    exact (bk.states i addr).2.2 idle
  have outX : ¬ (Z).Hit xs x :=
    fun ⟨y,w,member,addr⟩ => caseIn ⟨y,w,member,same.symm.trans addr⟩
  have old := h.prior a lay outX plus
  have extX := h.exterior a lay (a.old.live old.1) old.2
  have equal := extX.1.symm.trans (same.trans (h.still a lay caseIn).block)
  have live := a.chart.axes.mem_iff.mpr (insidePanel a.br.toExt
    ((axes (xs:=xs) (q:=q) (pool:=pool) (p:=p) a).mem_iff.mp mi))
  rw [Log.splitKey] at equal
  split at equal
  · exact Log.smallerBlock _ (a.old.live old.1) equal
  next out =>
    have info := h.exterior a lay live out
    exact a.old.idle _ live (info.2.1.symm.trans idle) _ old.1 equal

theorem bounded (roster : ∀ k ∈ q.units, (U).desk.Resting sc (pool k) (s.offset+k)) :
    (Z).desk.unrestricted := by
  intro i yes
  have tab := table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)
  by_cases caseIn : (Z).Hit xs i
  · obtain ⟨x,y,member,addr⟩ := caseIn
    obtain ⟨_,_,bk⟩ := Log.Packed.atLeg h.route h.placed member
    have site := (bk.states i addr).2.1.mp yes
    rw [tab.1]
    exact ((roster _ (h.route.member member).1.2.1).live _ site).1
  have old := (h.still a lay caseIn).named.symm.trans yes
  change (if s.desk.s.g.block i = s.desk.s.g.block D then false else s.desk.s.candidate i) = true at old
  split at old
  · contradiction
  next out =>
    exact (axes (xs:=xs) (q:=q) (pool:=pool) (p:=p) a).mem_iff.mpr
      (a.oldOut out (a.chart.axes.mem_iff.mp (a.old.bound _ old)))

#print axioms wired
#print axioms links
#print axioms marked
#print axioms neutral
#print axioms bounded
end Thread
end BoardCalendar
