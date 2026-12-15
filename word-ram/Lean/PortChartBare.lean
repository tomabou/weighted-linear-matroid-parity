import PortChartExchange
import PortChartMotionWake

/-!
# No pre-supplied port data on any pair-only normalized exposure

Read the entrance directly from the book, not from the owner
tag. The root line is identified from the live basis flags.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityDefect ParityGrowth

def shortDiary (a : Desk F P) : Diary := ⟨fun x => [a.s.entry x],fun x => [x]⟩

theorem present {E : Pairs Nat} {e : Nat × Nat} (m : e∈E)
    (p : i=e.1 ∨ i=e.2) : i∈ends E := by
  obtain ⟨x,y⟩ := e
  obtain ⟨b,c,eq⟩ := List.append_of_mem m
  rw [eq,ends_append,ends]
  exact List.mem_append_right _ (List.mem_cons.mpr (p.imp_right fun z => List.mem_cons.mpr (.inl z)))

theorem commonPair {E : Pairs Nat} {e f : Nat × Nat} (h : (ends E).Nodup)
    (m : e∈E) (n : f∈E) (l : i=e.1 ∨ i=e.2) (r : i=f.1 ∨ i=f.2) : e=f := by
  induction E with
  | nil => contradiction
  | cons g t ih =>
    obtain ⟨b,c⟩ := g
    simp only [ends,List.nodup_cons,List.mem_cons,_root_.not_or] at h
    rcases List.mem_cons.mp m with m|m <;> rcases List.mem_cons.mp n with n|n
    · exact m.trans n.symm
    · have := present n r
      grind
    · have := present m l
      grind
    exact ih h.2.2 m n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

#print axioms present
#print axioms commonPair
namespace Station
variable (sane : Station sc u s w) (free : w.cs=[])
include sane

theorem bare (free : w.cs=[]) (k : Nat) : s.mark k = none := by
  cases h : s.mark k with
  | none => rfl
  | some d =>
    obtain ⟨l,m,_⟩ := sane.ports.top _ _ h
    rw [free] at m
    contradiction

theorem basisBit {i : Nat} (mi : i∈ends (graph u)) :
    i∈s.desk.shelf.B ↔ s.desk.s.g.pos i=true := by
  have g := sane.armed.ready.table
  have real := g.part.mem_iff.mp mi
  rw [←rowBit sane.armed.ready.side (Desk.realAxis real)]
  refine ⟨fun m => List.mem_append_left _ m,fun m => ?_⟩
  exact (List.mem_append.mp real).resolve_right
    (fun z => Shelf.noCross sane.armed.ready.live.sparse m (List.mem_append_left _ z))


theorem shortRoot (si : s.desk.s.g.role i = .plus)
    (root : s.desk.s.prev (s.desk.s.g.block i)=none) :
    ∃ e∈graph u, single s.desk.shelf.B e = true ∧
      ∀ f∈graph u, single [i] f = true ↔ f=e := by
  have m := sane.plain.root _ si root
  have v := sane.armed.ready
  obtain ⟨e,he,both⟩ := sane.plain.tiny _ (v.live.live si) m
  obtain ⟨mi,mj,neq⟩ := sane.escrow.realAxes v.table he
  have eq : s.desk.s.g.block e.1=s.desk.s.g.block i := (both _ mi).mpr (.inl rfl)
  have who := (both _ (v.live.live si)).mp rfl
  have opp : s.desk.s.g.pos e.1 ≠ s.desk.s.g.pos e.2 := by
    rcases sane.plain.align e he (eq.symm ▸ m) with ⟨_,z,k⟩|yes
    · rw [eq] at k
      have idle := k.resolve_left (fun q => q root)
      have second := congrArg reverseRole z
      rw [idle,reverseTwice] at second
      change Role.idle = _ at second
      grind
    exact yes.1
  refine ⟨e,he,?_,?_⟩
  · obtain ⟨a,b⟩ := bothEnds he
    unfold ParityDefect.single
    simp only [sane.basisBit a,sane.basisBit b]
    revert opp
    cases s.desk.s.g.pos e.1 <;> cases s.desk.s.g.pos e.2 <;> decide
  intro f mf
  constructor
  · intro hit
    have here := ParitySenderReal.occurs hit
    simp only [List.mem_singleton] at here
    exact commonPair (List.nodup_append.mp (v.table.distinct sane.escrow.layout)).1 mf he
      (here.imp Eq.symm Eq.symm) who
  rintro rfl
  rcases who with rfl|rfl <;> simp [ParityDefect.single,neq,Ne.symm neq]

include free
theorem shortFull {r : Nat} (si : s.desk.s.g.role i=.plus)
    (parent : s.desk.s.prev (s.desk.s.g.block i)=some r) (e : Nat × Nat) (m : e∈graph u) :
    e.1∈[s.desk.s.entry i,i] ↔ e.2∈[s.desk.s.entry i,i] := by
  have v := sane.armed.ready
  obtain ⟨f,_,both⟩ := sane.plain.tiny _ (v.live.live si) (sane.bare free _)
  have a := (both _ (v.live.live si)).mp rfl
  have gate := v.live.book.entrance si parent
  have gg : s.desk.s.entry i=f.1 ∨ s.desk.s.entry i=f.2 :=
    (both _ (v.live.bound _ gate.1)).mp gate.2
  have ne : s.desk.s.entry i≠i := fun e => (v.live.book.parent _ _ si parent).2.2.1 (show s.desk.s.g.role (s.desk.s.entry i) = .plus from (by rw [e,si]))
  have point (j : Nat) (mj : j∈s.desk.shelf.axes) :
      j∈[s.desk.s.entry i,i] ↔ s.desk.s.g.block j=s.desk.s.g.block i := by
    rw [both j mj]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  obtain ⟨l,y,_⟩ := sane.escrow.realAxes sane.armed.ready.table m
  rw [point _ l,point _ y,sane.escrow.whole e m]

theorem shortPorts : (shortDiary s.desk).Ports s.desk (w.wires s.desk) := by
  constructor
  · intro i si
    refine ⟨List.mem_cons_self,onePort [i] i List.mem_cons_self
      (fun _ _ _ _ h _ => List.mem_singleton.mp h),?_⟩
    intro j mj
    obtain rfl := List.mem_singleton.mp mj
    exact ⟨rfl,fun _ => si⟩
  intro i r si pr
  have v := sane.armed.ready.live
  have gate : s.desk.s.g.role (s.desk.s.entry i) ≠ .plus :=
    (v.book.parent _ _ si pr).2.2.1
  refine ⟨List.mem_cons_self,onePort [s.desk.s.entry i,i] _ List.mem_cons_self ?_,
    Or.inl (fun _ _ l h => (List.mem_singleton.mp l).trans (List.mem_singleton.mp h).symm),?_⟩
  · rintro S ⟨l,m,_⟩
    rw [free] at m
    contradiction
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  exact ⟨(v.book.entrance si pr).2,fun e => gate ((List.mem_singleton.mp e).symm ▸ si),gate⟩

theorem unboxed : Cards u s w (shortDiary s.desk) := by
  have impossible {T : Nat → Prop} (h : (w.wires s.desk).pos T) : False := by
    obtain ⟨i,m,_⟩ := h
    rw [free] at m
    contradiction
  have visit (L : List Nat) : w.Visits L := by simp [Books.Visits,free]
  exact ⟨sane.shield.openEdges,⟨by simp [Laminar,free],by simp [free]⟩,
    by simp [ProtectedLinks,free],sane.shortPorts free,
    ⟨fun _ h => False.elim (impossible h),fun _ h => False.elim (impossible h),
      fun _ si rt => sane.shortRoot si rt,fun _ _ si pa => sane.shortFull free si pa⟩,
    ⟨fun _ _ _ => visit _,fun _ _ _ _ => visit _⟩⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P]

theorem direct (contact : s.desk.meet=some (x,y))
    (apart : s.desk.ancestorAt x ≠ s.desk.ancestorAt y) :
    let L := (shortDiary s.desk).walk s.desk x y
    let b := w.propose s (shortDiary s.desk) x y
    Basis (normalized u) u.rows b.B' ∧ defect b.B (graph u) = defect b.B' (graph u) + 2 ∧
      L.Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X ≠ [] ∧
      ParityNonzero.Only b.M b.X b.Y b.matching :=
  (sane.unboxed free).verified sane.escrow sane.armed.ready contact apart

#print axioms bare
#print axioms basisBit
#print axioms shortRoot
#print axioms shortFull
#print axioms shortPorts
#print axioms unboxed
#print axioms direct
end Station
end PortChart.Exit
