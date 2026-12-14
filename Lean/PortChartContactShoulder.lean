import PortLibraryHot

/-! A donor with equal exterior arms is suppressed as a future sender,
but it still has an ordinary BR4 word in the freshly formed cut.  This
is a statement about the actual inscribed table, not a new existential
search and not a claim that the donor can send. -/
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



theorem WordReserve.openShadow (p : WordReserve u s w xs) (h : Turnstile sc u s w)
    (paid : UnderPaid s w c) (fork : Fork h.corner.family x y c)
    (st : s.desk.s.before c=some r) (eq : c.i=c.j)
    (ci : s.desk.s.candidate i=true) (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) :
    Branch.SignedRequest (p.openAtlas h paid) c i ((signedNotes s.desk s.mark xs).J i) := by
  refine ⟨inside,fun si=>⟨p.openLock h paid inside si,?_⟩,fun _ _=>eq,?_⟩
  · intro j mj
    cases pr : s.desk.s.prev (s.desk.s.g.block i) with
    | some r => exact ((p.openPorts h paid).enter i r si pr).2.2.2 j mj |>.2.2
    | none =>
      have pp : s.desk.s.before c=none := (fork.chamber inside pr).2.2
      exact False.elim (Option.some_ne_none _ (st.symm.trans pp))
  intro no j seen same
  obtain ⟨l,a⟩ := seen.parent
  exact p.openReplace h paid seen.inside seen.live a ci same.symm no

theorem WordReserve.shadowSelection (p : WordReserve u s w xs) (h : Turnstile sc u s w)
    (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y) (paid : UnderPaid s w c)
    (same : c.i=c.j)
    (ci : s.desk.s.candidate i=true) (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) :
    Branch.Roll (h.corner.book.allUnits h.corner.unused) c
      (Branch.choose s.desk.s.g c i) ∧
    Ribbon u s.desk w c r i (signedSpan s.desk (signedNotes s.desk s.mark xs) c i) := by
  have v := h.corner
  have wind := h.escrow.latchWindow v h.shield.openEdges
  have req := p.openShadow h paid fork st same ci inside
  have sx := ParitySenderTrack.finish fork.left
  have sy := ParitySenderTrack.finish fork.right
  have edge := (v.collisionEdge wind sx sy other).mpr ⟨signal.2,signal.1⟩
  have loc := v.locality wind (p.openPorts h paid)
  have wr := Branch.signedSelection (latchFork v fork) st edge other loc (h.stock.cab.top.nest _) req
  have b := p.openWeft h ci wr.toRoll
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



theorem WordStock.hotShoulder (p : WordStock u s w xs) (h : Turnstile sc u s w)
    (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (paid : UnderPaid s w c)
    (same : c.i=c.j) :
    let i := s.desk.s.mouth c
    let L := signedInscribe s.desk s.mark c t xs i
    let v := w.folder s.desk c t b
    Ward u (latch s c t b).desk v i b L ∧ Occupies u v (b::L) ∧
      ∀j∈L,area s.desk c t j=true := by
  have v := h.corner
  have ci : s.desk.s.candidate (s.desk.s.mouth c)=true :=
    (v.book.entrance fork.root.1 (fork.root.2.2.trans st)).1
  have group := (Book.opening v.book rfl fork st).2.1
  dsimp only
  rw [signedInscribe,ite_eq_left group]
  obtain ⟨roll,l⟩ := p.words.shadowSelection h signal fork st other paid same ci group
  have inside := fun j m=>show area s.desk c t j=true from
    decide_eq_true (.inr ⟨l.axis m,l.mask j m⟩)
  refine ⟨l.latchInside h.escrow h.table v (units:=v.family) rfl fork st fr,
    (p.openLoad h ci roll).inner h.escrow.toNetwork st fr l.target inside,?_⟩
  intro j mj
  rcases List.mem_cons.mp mj with rfl|old
  · exact atTip ..
  exact inside _ old

theorem Library.hotShoulder (p : Library u s w routes storage) (h : Turnstile sc u s w)
    (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (paid : UnderPaid s w c)
    (same : c.i=c.j) :
    let i := s.desk.s.mouth c
    let L := signedInscribe s.desk s.mark c t (indexWords s w storage) i
    let v := w.folder s.desk c t b
    Volume u (latch s c t b).desk v i b L ∧ Occupies u v (b::L) ∧
      ∀j∈L,area s.desk c t j=true := by
  have l := (p.read h.escrow.toNetwork h.ports).hotShoulder h signal fork st other fr paid same
  exact ⟨l.1.volume,l.2⟩

#print axioms WordReserve.openShadow
#print axioms WordReserve.shadowSelection
#print axioms WordStock.hotShoulder
#print axioms Library.hotShoulder
end PortChart.Exit
