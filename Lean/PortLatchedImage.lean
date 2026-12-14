import PortLatchedAtlas
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Copy the parent proxy to a fresh tip on the unsealed chart. All
matrix entries used here come from the old arm and its known stem.
No claim is made about other, possibly touching, gate corners. -/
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

open ParityInsert ParityProjection ParityProgressWitness

theorem Escrow.latchTip (h : Escrow sc u a mark w) (act : a.Unsealed sc)
    {units : ParityUnits.Units a.s.g Nat} (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) (st : a.s.before c=some r)
    (mi : i∈a.shelf.axes) (ii : a.s.g.block i∈c.keys a.s.g.block) :
    (w.wires a).edge r i ↔ ((w.folder a c t b).wires (a.clip c t b)).edge t i := by
  have inside := (Shelf.inside fr mi).mpr ii
  obtain ⟨_,no,hit⟩ := act.oldStem prev f st
  have cp := tipEntry act.sparse fr st hit mi inside
  have ed := Book.opening act.book prev f st
  have old : c.parent a.s.g.block units.prev=some r := by rw [prev];exact st
  have hr := h.ledger.prices _ (act.book.candidate (f.incoming old).1)
  have sepL : sep w.sets w.q w.cs r i =
      ParityShieldPort.depth w.sets w.q w.cs r + ParityShieldPort.depth w.sets w.q w.cs i :=
    Border.disjoint fun j m o₁ o₂ => False.elim (no ((h.loc.block j m _ _ o₁ o₂).symm ▸ ii))
  have sepR : sep w.sets w.q w.cs t i =
      ParityShieldPort.depth w.sets w.q w.cs t + ParityShieldPort.depth w.sets w.q w.cs i :=
    Border.disjoint fun j m on _ => False.elim (fr.1 (h.loc.scope j m _ on))
  have tip : posted w a c t b t = -a.s.g.h (a.s.mouth c) := if_pos rfl
  have tie := ed.2.2
  change (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _) ↔ (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _)
  rw [cp,w.folderSep a c t b t i,w.folderP,tip,posted,oldPrice fr mi,sepL,sepR,h.bareTip fr]
  apply and_congr Iff.rfl
  unfold ParityProgressWitness.height at hr
  grind


theorem Escrow.latchImage (h : Escrow sc u a mark w) (act : a.Unsealed sc)
    {units : ParityUnits.Units a.s.g Nat} (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) (st : a.s.before c=some r)
    (live : ∀ j∈L,j∈a.shelf.axes) (inMask : ∀ j∈L,a.s.g.block j∈c.keys a.s.g.block)
    (mi : i∈L) (only : Unique (w.wires a) (holes (r::L) i)) :
    Unique ((w.folder a c t b).wires (a.clip c t b)) (holes (t::L) i) := by
  have ex := (act.oldStem prev f st).2.1
  have old := w.foldPos a c t b
  have copy := fun j m=>h.latchTip act prev f fr st (live j m) (inMask j m)
  apply Transfer.image (fun m=>ex (inMask r m)) (fun m=>fr.1 (live t m)) mi _ copy _ _
    (fun _ => (old _).mpr) _ only
  · intro j mj l ml
    exact w.sameWire fr (live _ mj) (live _ ml)
      (((Shelf.inside fr (live _ mj)).mpr (inMask _ mj)).trans
        ((Shelf.inside fr (live _ ml)).mpr (inMask _ ml)).symm)
  · intro j mj
    rw [Books.symmetric,Books.symmetric _ _ j t]
    exact copy _ mj
  · rintro _ ⟨k,m,_,rfl⟩ on j mj q
    exact ex ((h.loc.block _ m _ _ on q).symm ▸ inMask _ mj)
  intro U pos
  refine ⟨(old U).mp pos,?_⟩
  obtain ⟨k,m,_,rfl⟩ := (old U).mp pos
  exact fun on=>fr.1 (h.loc.scope _ m _ on)


theorem Ribbon.latchInside (q : Ribbon u a w c r i L) (h : Escrow sc u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (v : a.Unsealed sc) {units : ParityUnits.Units a.s.g Nat}
    (prev : units.prev=a.s.prev) (f : Fork units x y c)
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b)) :
    Ward u (a.clip c t b) (w.folder a c t b) i b (t::L) := by
  have part (j : Nat) (m : j∈t::L) : area a c t j=true := by
    rcases List.mem_cons.mp m with rfl|p
    · exact atTip ..
    exact decide_eq_true (.inr ⟨q.axis p,q.mask j p⟩)
  have miss : b∉L := fun m=>fr.2.1 (q.axis m)
  have miss' : t∉L := fun m=>fr.1 (q.axis m)
  have pt : i∈t::L := List.mem_cons_of_mem _ q.target
  refine ⟨pt,?_,fun j m=>(areaInside fr st (part j m)).1,
    fun j m=>(areaInside fr st (part j m)).2.trans (areaInside fr st (part i pt)).2.symm,
    q.whole.inner h.toNetwork g st fr,
    h.latchImage v prev f fr st (fun _ m=>q.axis m) q.mask q.target q.only⟩
  have ne : b≠t := fr.2.2.symm
  simp only [List.nodup_cons,List.mem_cons,_root_.not_or]
  exact ⟨⟨ne,miss⟩,miss',q.nd⟩


#print axioms Escrow.latchTip
#print axioms Escrow.latchImage
#print axioms Ribbon.latchInside
end PortChart.Exit
