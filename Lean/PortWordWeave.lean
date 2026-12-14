import PortWordStrip
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A normal charged collision now has a ribbon for every retained
candidate, with the old negative blocks oriented independently. -/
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


structure Weft (u : Input F P) (s : Frontline F P) (w : Books P) (L H : List Nat) : Prop where
  axis : H⊆s.desk.shelf.axes
  nd : H.Nodup
  mask : ∀j∈H,s.desk.s.g.block j∈L.map s.desk.s.g.block
  whole : Bundle u w H

namespace WordReserve
variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

omit [DecidableEq P] in
theorem weft (ci : s.desk.s.candidate i=true)
    (q : Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c L) :
    Weft u s w L (L.flatMap (stripFor s.desk (signedNotes s.desk s.mark xs) i)) := by
  induction L with
  | nil =>
    simp only [List.flatMap_nil]
    exact ⟨List.nil_subset _,List.nodup_nil,(fun _ m=>nomatch m),
      ⟨fun _ _=>iff_of_false (by simp) (by simp),Books.Visits.empty w⟩⟩
  | cons j l ih =>
    have a := q.all j List.mem_cons_self
    obtain ⟨r,pr⟩ := a.parent
    have e := (h.strip xs a.live pr ci).valid p h a.live pr
    have nd := List.nodup_cons.mp q.nd
    have rest := ih ⟨nd.2,fun _ m=>q.all _ (List.mem_cons_of_mem _ m)⟩
    rw [List.flatMap_cons]
    refine ⟨?_,List.nodup_append.mpr ⟨e.nd,rest.nd,?_⟩,?_,e.whole.append rest.whole⟩
    · intro k mk
      exact (List.mem_append.mp mk).elim (fun m=>e.axis m) (fun m=>rest.axis m)
    · rintro k mk _ m rfl
      exact nd.1 ((e.group _ mk) ▸ rest.mask _ m)
    intro k mk
    rcases List.mem_append.mp mk with car|tail
    · exact List.mem_cons.mpr (.inl (e.group _ car))
    exact List.mem_cons_of_mem _ (rest.mask _ tail)

noncomputable def atlas (p : WordReserve u s w xs) (h : Station sc u s w) (paid : w.paidAll) :=
  h.armed.ready.live.bookAtlas (h.escrow.window h.armed.ready.live h.shield.openEdges)
    (p.ports h (.paid h.ports paid))

omit [DecidableEq P] in
theorem request (paid : w.paidAll) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Branch.SignedRequest (p.atlas h paid) c i ((signedNotes s.desk s.mark xs).J i) := by
  refine ⟨keep.2.1,fun si=>⟨p.lock h paid si,?_⟩,h.single fork st keep,?_⟩
  · intro j mj
    cases pr : s.desk.s.prev (s.desk.s.g.block i) with
    | some r => exact ((p.ports h (.paid h.ports paid)).enter i r si pr).2.2.2 j mj |>.2.2
    | none =>
      have pp : s.desk.s.before c=none := (fork.chamber keep.2.1 pr).2.2
      exact False.elim (Option.some_ne_none _ (st.symm.trans pp))
  intro no j seen eq
  obtain ⟨l,a⟩ := seen.parent
  exact p.replace h paid seen.live a keep.1 eq.symm no

theorem weave (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c
      (Branch.choose s.desk.s.g c i) ∧
    Ribbon u s.desk w c r i (signedSpan s.desk (signedNotes s.desk s.mark xs) c i) := by
  have v := h.armed.ready.live
  have wind := h.escrow.window v h.shield.openEdges
  have paid := period.atMeet v hit
  have req := p.request h paid fork st keep
  obtain ⟨⟨o,l,r⟩,eq,t⟩ := v.found hit
  have edge := (v.collisionEdge wind l r o).mpr ⟨t,eq⟩
  have loc := v.locality wind (p.ports h (.paid h.ports paid))
  have wr := Branch.signedSelection (richFork v fork) st edge o loc (top.nest _) req
  have b := p.weft h keep.1 wr.toRoll
  refine ⟨wr.toRoll,wr.target,b.axis,b.nd,?_,b.whole,wr.unique⟩
  intro j mj
  obtain ⟨l,m,e⟩ := List.mem_map.mp (b.mask _ mj)
  exact e ▸ (wr.toRoll.all l m).inside

#print axioms weft
#print axioms request
#print axioms weave
end WordReserve
end PortChart.Exit

