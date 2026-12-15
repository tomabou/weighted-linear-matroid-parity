import PortLatchedImage
import PortLatchedStrip
import PortLatchedFocus
import BoardLatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact BR4 table refresh after a hot release. In particular the
pair need not be the first lexicographic collision, the pre-chart
need not protect the released corner, and other zero-price events
may still be queued. -/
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


theorem preserveYarn (s : Frontline F P) (c : Cutout) (xs : Nat→List Nat)
    (i : Nat) (L : List Nat)
    (inside : ∀j∈L,s.desk.s.g.block j∈c.keys s.desk.s.g.block) :
    Branch.yarn s.desk.s.g (localDiary s c xs).I (localDiary s c xs).J i
      ((signedNotes s.desk s.mark xs).J i) L =
      L.flatMap (stripFor s.desk (signedNotes s.desk s.mark xs) i) := by
  unfold Branch.yarn
  induction L with
  | nil => rfl
  | cons j tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih (fun _ m=>inside _ (List.mem_cons_of_mem _ m))]
    simp only [stripFor,Branch.inletFor,localDiary,if_pos (inside j List.mem_cons_self)]

theorem WordReserve.latchSelection (p : WordReserve u s w xs) (h : Turnstile sc u s w)
    (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y) (paid : UnderPaid s w c)
    (keep : s.desk.s.keep c i) :
    Branch.Roll (h.corner.book.allUnits h.corner.unused) c
      (Branch.choose s.desk.s.g c i) ∧
    Ribbon u s.desk w c r i (signedSpan s.desk (signedNotes s.desk s.mark xs) c i) := by
  have v := h.corner
  have wind := h.escrow.latchWindow v h.shield.openEdges
  have req := p.openRequest h paid fork st keep
  have sx := ParitySenderTrack.finish fork.left
  have sy := ParitySenderTrack.finish fork.right
  have edge := (v.collisionEdge wind sx sy other).mpr ⟨signal.2,signal.1⟩
  have loc := v.locality wind (p.openPorts h paid)
  have wr := Branch.signedSelection (latchFork v fork) st edge other loc (h.stock.cab.top.nest _) req
  have b := p.openWeft h keep.1 wr.toRoll
  have eq : Branch.yarn s.desk.s.g (p.openAtlas h paid).I (p.openAtlas h paid).J i
      ((signedNotes s.desk s.mark xs).J i) (Branch.choose s.desk.s.g c i) =
      signedSpan s.desk (signedNotes s.desk s.mark xs) c i :=
    preserveYarn s c xs i _ (fun _ mj=>(wr.toRoll.all _ mj).inside)
  refine ⟨wr.toRoll,?_,b.axis,b.nd,?_,b.whole,?_⟩
  · rw [←eq]
    exact wr.target
  · intro j mj
    obtain ⟨l,m,e⟩ := List.mem_map.mp (b.mask _ mj)
    exact e ▸ (wr.toRoll.all l m).inside
  rw [←eq]
  exact wr.unique

theorem Library.forced (p : Library u s w routes storage) (h : Turnstile sc u s w)
    (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (paid : UnderPaid s w c) :
    Library u (latch s c t b) (w.folder s.desk c t b)
      (Reopen.Gauge.Stack.extend s.desk w c routes)
      (addVolumes w storage (signedInscribe s.desk s.mark c t (indexWords s w storage))) := by
  have v := h.corner
  have q := p.read h.escrow.toNetwork h.ports
  have plan := v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  apply p.bind h.escrow.toNetwork plan st fr (fun _ m=>v.bound _ m.1)
  intro i keep
  rw [signedInscribe,if_pos (show s.desk.s.g.block i∈c.keys s.desk.s.g.block from keep.2.1)]
  obtain ⟨roll,l⟩ := q.words.latchSelection h signal fork st other paid keep
  have inside := fun j m=>show area s.desk c t j=true from
    decide_eq_true (.inr ⟨l.axis m,l.mask j m⟩)
  refine ⟨l.latchInside h.escrow h.table v (units:=v.family) rfl fork st fr,
    (q.openLoad h keep.1 roll).inner h.escrow.toNetwork st fr l.target inside,?_⟩
  intro j mj
  rcases List.mem_cons.mp mj with rfl|old
  · exact atTip ..
  exact inside _ old

#print axioms preserveYarn
#print axioms WordReserve.latchSelection
#print axioms Library.forced
end PortChart.Exit
