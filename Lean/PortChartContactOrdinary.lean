import PortLibraryHot
import PortChartContactShoulder

/-! The same donor guarantee for ordinary (non-latched) folds.
It is a guarantee about the already computed row of addVolumes. -/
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
namespace WordReserve
variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

theorem shoulderRequest (paid : w.paidAll) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (same : c.i=c.j)
    (ci : s.desk.s.candidate i=true) (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) :
    Branch.SignedRequest (p.atlas h paid) c i ((signedNotes s.desk s.mark xs).J i) := by
  refine ⟨inside,fun si=>⟨p.lock h paid si,?_⟩,fun _ _=>same,?_⟩
  · intro j mj
    cases pr : s.desk.s.prev (s.desk.s.g.block i) with
    | some r => exact ((p.ports h (.paid h.ports paid)).enter i r si pr).2.2.2 j mj |>.2.2
    | none =>
      have pp : s.desk.s.before c=none := (fork.chamber inside pr).2.2
      exact False.elim (Option.some_ne_none _ (st.symm.trans pp))
  intro no j seen eq
  obtain ⟨l,a⟩ := seen.parent
  exact p.replace h paid seen.live a ci eq.symm no

theorem shoulderSelect (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (same : c.i=c.j)
    (ci : s.desk.s.candidate i=true) (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) :
    Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c
      (Branch.choose s.desk.s.g c i) ∧
    Ribbon u s.desk w c r i (signedSpan s.desk (signedNotes s.desk s.mark xs) c i) := by
  have v := h.armed.ready.live
  have wind := h.escrow.window v h.shield.openEdges
  have paid := period.atMeet v hit
  have req := p.shoulderRequest h paid fork st same ci inside
  obtain ⟨⟨o,l,r⟩,eq,t⟩ := v.found hit
  have edge := (v.collisionEdge wind l r o).mpr ⟨t,eq⟩
  have loc := v.locality wind (p.ports h (.paid h.ports paid))
  have wr := Branch.signedSelection (richFork v fork) st edge o loc (top.nest _) req
  have b := p.weft h ci wr.toRoll
  refine ⟨wr.toRoll,wr.target,b.axis,b.nd,?_,b.whole,wr.unique⟩
  intro j mj
  obtain ⟨l,m,e⟩ := List.mem_map.mp (b.mask _ mj)
  exact e ▸ (wr.toRoll.all l m).inside


end WordReserve

theorem WordStock.shoulder (p : WordStock u s w xs) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (same : c.i=c.j) :
    let i := s.desk.s.mouth c
    let L := signedInscribe s.desk s.mark c t xs i
    let v := w.folder s.desk c t b
    Ward u (bindWord s c t b).desk v i b L ∧ Occupies u v (b::L) ∧
      ∀j∈L,area s.desk c t j=true := by
  have v := h.armed.ready.live
  have ci : s.desk.s.candidate (s.desk.s.mouth c)=true :=
    (v.book.entrance fork.root.1 (fork.root.2.2.trans st)).1
  have group := (Book.opening v.book rfl fork st).2.1
  dsimp only
  rw [signedInscribe,ite_eq_left group]
  obtain ⟨roll,l⟩ := p.words.shoulderSelect h top period hit fork st same ci group
  have inside := fun j m=>show area s.desk c t j=true from
    decide_eq_true (.inr ⟨l.axis m,l.mask j m⟩)
  refine ⟨l.inside h.escrow h.armed.ready.table v (units:=v.family) rfl fork st fr,
    (p.load h ci roll).inner h.escrow.toNetwork st fr l.target inside,?_⟩
  intro j mj
  rcases List.mem_cons.mp mj with rfl|old
  · exact atTip ..
  exact inside _ old

theorem Library.shoulder (p : Library u s w routes storage) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (same : c.i=c.j) :
    let i := s.desk.s.mouth c
    let L := addVolumes w storage (signedInscribe s.desk s.mark c t (indexWords s w storage))
      (Desk.spare w.cs) i
    let v := w.folder s.desk c t b
    Volume u (bindWord s c t b).desk v i b L ∧ Occupies u v (b::L) ∧
      ∀j∈L,area s.desk c t j=true := by
  have l := (p.read h.escrow.toNetwork h.ports).shoulder h top period hit fork st fr same
  dsimp only
  rw [addVolumes,ite_eq_left rfl]
  exact ⟨l.1.volume,l.2⟩

#print axioms WordReserve.shoulderSelect
#print axioms WordStock.shoulder
#print axioms Library.shoulder
end PortChart.Exit
