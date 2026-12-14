import PortLibraryRun
import BoardMounted
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The latch input is an unsealed corner and is not a LiveState. The
BR4 atlas uses only its book, active incidences, neutral blocks and
support. No forbidden-rectangle hypothesis is reintroduced here. -/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
  ParitySenderTrack ParitySenderPair ParitySenderReal ParitySenderCuts
  ParityBR ParityBare ParityDefect ParityLayout
variable {F P : Type}


namespace Desk.Unsealed
variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {a : Desk F P} {G : Graph Nat} {d : Diary} {i j x y r : Nat}
variable (v : a.Unsealed sc) (w : a.Window G) (p : d.Ports a G)

include v w
theorem bookExterior (m : a.s.g.role x = .plus)
    (eq : a.s.g.block i = a.s.g.block x) (out : Outside a.s.g i j)
    (hit : G.edge i j) : a.s.candidate i = true :=
  (w.exposed _ _ out hit).resolve_right (fun idle =>
    v.idle i (w.live _ _ hit) idle x m eq.symm)

theorem collisionEdge (m : a.s.g.role i = .plus) (n : a.s.g.role j = .plus)
    (out : Outside a.s.g i j) :
    G.edge i j ↔ Touch a.shelf.M i j ∧ a.s.g.h i + a.s.g.h j = 0 :=
  w.tight _ _ out (v.book.candidate m) (v.book.candidate n)

theorem gateEdge (m : a.s.g.role x = .plus) (e : a.s.prev (a.s.g.block x) = some r) :
    G.edge r (a.s.entry x) := by
  obtain ⟨sr,lt,_,pay⟩ := v.book.parent _ _ m e
  obtain ⟨gate,eq⟩ := v.book.entrance m e
  have off : Outside a.s.g r (a.s.entry x) := by
    intro same
    unfold Book.entry at same
    rw [same,eq] at lt
    exact Nat.lt_irrefl _ lt
  exact (w.tight _ _ off (v.book.candidate sr) gate).mpr ⟨v.links _ _ m e,pay⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

noncomputable def bookAtlas (v : a.Unsealed sc) (w : a.Window G) (p : d.Ports a G) :
    Atlas (v.book.allUnits v.unused) G where
  J := d.J
  I := d.I
  gate := a.s.entry
  rev := w.rev
  shift := a.s.shift sc
  tight := fun _ _ h e => v.book.tight h.2.1 h.2.2
    ((v.collisionEdge w h.2.1 h.2.2 h.1).mp e).2
  output := by
    intro v₀ m
    obtain ⟨mem,_,facts⟩ := p.out v₀ m
    refine ⟨mem,?_⟩
    intro i hi
    have b := facts i hi
    exact ⟨b.1,fun _ o e => b.2 (v.bookExterior w m b.1 o e)⟩
  input := by
    intro v₀ r m prior
    obtain ⟨mem,_,_,facts⟩ := p.enter v₀ r m prior
    refine ⟨mem,v.gateEdge w m prior,?_⟩
    intro j hj
    obtain ⟨bj,miss,off⟩ := facts j hj
    refine ⟨bj,miss,?_⟩
    intro i si out hit t ht
    have atJ := v.bookExterior w m bj (Ne.symm out) (w.rev _ _ hit)
    have eq := ((w.tight _ _ out (v.book.candidate si) atJ).mp hit).2
    exact (v.book.recorded v.unused ht).2 j i ⟨atJ,bj⟩ off si eq
  listed := by
    intro x r _ prior t ht
    exact (v.book.enterAt v.unused ht (by change a.s.prev _ = some r at prior; simp [prior])).symm


include p
theorem locality : ParitySenderPair.Local (v.bookAtlas w p) :=
  ⟨w.confined,fun _ m => (p.out _ m).2.1,fun _ _ m e =>
    ⟨(p.enter _ _ m e).2.1,(p.enter _ _ m e).2.2.1⟩⟩


#print axioms bookAtlas
#print axioms locality
end Desk.Unsealed
end ForestLine.Executable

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

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false

theorem Escrow.latchWindow (e : Escrow sc u a mark w) (live : a.Unsealed sc) (op : OpenEdges a) : a.Window (w.wires a) := by
  refine ⟨?_,?_,fun _ _ h => (Shelf.places live.sparse h.1).1,
    fun _ _ out edge => op _ _ edge.1 out,?_⟩
  · rintro _ ⟨k,m,_,rfl⟩ i j hi hj
    exact e.loc.block k m i j hi hj
  · intro i j h
    refine ⟨h.1.symm,?_⟩
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact h.2
  intro i j out ci cj
  change (Touch a.shelf.M i j ∧ sep _ _ _ _ _ = _) ↔ _
  rw [e.ledger.prices _ ci,e.ledger.prices _ cj,ParityProgressNext.separate
    (fun k m b => Bool.eq_false_iff.mpr (fun t => out (e.loc.block k m i j b t)))]
  unfold ParityProgressWitness.height
  grind


theorem latchWay (v : a.Unsealed sc) (e : Way v.family i L j) :
    Way (v.book.allUnits v.unused) i L j := by
  induction e with
  | last z => exact .last z
  | next s p _ ih => exact .next s p ih

theorem latchFork (v : a.Unsealed sc) (e : Fork v.family x y c) :
    Fork (v.book.allUnits v.unused) x y c :=
  ⟨latchWay v e.left,latchWay v e.right,e.share,e.nonempty,e.unique,e.above⟩


#print axioms Escrow.latchWindow
#print axioms latchFork
end PortChart.Exit
