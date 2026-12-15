import PortChartTransfer
import PortChartBarrier

/-!
# Exact transfer of a newly formed local arm

On any arm internal to the new block both orientations keep all old edges
and replace the exterior sender by its scaled copy on the new tip. The
zero-price birth changes neither the old quota system nor its separation.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityInsert ParityProjection ParityProgressWitness
variable {r t b : Nat} {c : Cutout} [Field F]

variable {S : ForestLine.Executable.Shelf F} {C : Clip}

theorem sameInterior (fr : S.Fresh C) (mi : i∈S.axes) (mj : j∈S.axes)
    (ii : C.inside i = true) (jj : C.inside j = true) :
    (S.applyClip C).M i j=S.M i j := by
  obtain ⟨it,ib⟩ := Shelf.freed fr mi
  obtain ⟨jt,jb⟩ := Shelf.freed fr mj
  rw [Shelf.applyClip]
  cases C.stem with
  | none => rfl
  | some r =>
    dsimp only
    split
    · simp only [Shelf.prepare,ParityInsert.create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right it,
        ite_eq_right jb,external,ii]
      grind
    · simp only [Shelf.prepare,ParityInsert.create,↓reduceIte,border,ite_eq_right ib,ite_eq_right jt,
        external,jj]
      grind

theorem sameBank (fr : S.Fresh C) (mi : i∈S.axes) (mj : j∈S.axes)
    (same : C.inside i = C.inside j) :
    Touch S.M i j ↔ Touch (S.applyClip C).M i j := by
  unfold Touch
  cases oi : C.inside i with
  | false => rw [Shelf.sameExterior fr mi mj oi (same.symm.trans oi),
      Shelf.sameExterior fr mj mi (same.symm.trans oi) oi]
  | true => rw [sameInterior fr mi mj oi (same.symm.trans oi),
      sameInterior fr mj mi (same.symm.trans oi) oi]

theorem scalarCopy (x y : F) (hy : y≠0) : x≠0 ↔ x/y≠0 := by
  rw [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hy
  grind

theorem tipEntry (v : S.Sparse) (fr : S.Fresh C) (st : C.stem=some r)
    (hit : Touch S.M r C.gate) (mi : i∈S.axes) (ii : C.inside i=true) :
    Touch S.M r i ↔ Touch (S.applyClip C).M C.tip i := by
  have sp := Shelf.sparse v fr
  have ib := (Shelf.freed fr mi).2
  rcases hit with h|h
  · have row := (v.2 _ _ h).1
    have new : C.tip∈(S.applyClip C).rows := by
      rw [Shelf.applyClip,st]
      simp only [ite_eq_left row]
      exact List.mem_append_right _ List.mem_cons_self
    have no : ¬S.M i r≠0 := fun z=>Shelf.noCross v row (v.2 _ _ z).2
    have no' : ¬(S.applyClip C).M i C.tip≠0 := fun z=>Shelf.noCross sp new (sp.2 _ _ z).2
    rw [Touch,Touch,or_iff_left no,or_iff_left no']
    simp only [Shelf.applyClip,st,ite_eq_left row,Shelf.prepare,ParityInsert.create,
      Bool.false_eq_true,↓reduceIte,border,ite_eq_right ib,alpha,ii]
    exact scalarCopy _ _ h
  have col := (v.2 _ _ h).2
  have notRow : r∉S.rows := fun m=>Shelf.noCross v m col
  have new : C.tip∈(S.applyClip C).cols := by
    rw [Shelf.applyClip,st]
    simp only [ite_eq_right notRow]
    exact List.mem_append_right _ List.mem_cons_self
  have no : ¬S.M r i≠0 := fun z=>Shelf.noCross v (v.2 _ _ z).1 col
  have no' : ¬(S.applyClip C).M C.tip i≠0 := fun z=>Shelf.noCross sp (sp.2 _ _ z).1 new
  rw [Touch,Touch,or_iff_right no,or_iff_right no']
  simp only [Shelf.applyClip,st,ite_eq_right notRow,Shelf.prepare,ParityInsert.create,
    ↓reduceIte,border,ite_eq_right ib,alpha,ii,ParityProjection.turn]
  exact scalarCopy _ _ h

variable [IntModule P] [LE P] {sc : Scalars P}
omit [Field F] [LE P] in
theorem Books.folderSep (w : Books P) (a : Desk F P) (c : Cutout) (t b i j : Nat) :
    let u := w.folder a c t b
    sep u.sets u.q u.cs i j=sep w.sets w.q w.cs i j := by
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  unfold folder
  dsimp only
  split
  · rfl
  exact (newMetrics (S:=w.sets) (q:=w.q) (p:=w.p) free (area a c t) i j).1

omit [Field F] [LE P] in
theorem Books.folderP (w : Books P) (a : Desk F P) (c : Cutout) (t b : Nat) :
    (w.folder a c t b).p=posted w a c t b := by
  unfold folder
  dsimp only
  split <;> rfl

theorem Books.sameWire (w : Books P) (fr : a.shelf.Fresh (a.tag c t b))
    (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes)
    (same : (a.tag c t b).inside i=(a.tag c t b).inside j) :
    (w.wires a).edge i j ↔ ((w.folder a c t b).wires (a.clip c t b)).edge i j := by
  change (_ ∧ _=_) ↔ (_ ∧ _=_)
  rw [sameBank fr mi mj same,w.folderSep a c t b i j,w.folderP,posted,
    oldPrice fr mi,oldPrice fr mj]
  exact Iff.rfl

theorem Books.symmetric (w : Books P) (a : Desk F P) (i j : Nat) :
    (w.wires a).edge i j ↔ (w.wires a).edge j i := by
  change (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _) ↔ (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _)
  rw [Touch,Touch,or_comm,ParityTight.sep_symm,AddCommMonoid.add_comm]

omit [Field F] [LE P] in
theorem Network.bareTip (h : Network u a mark w) (fr : a.shelf.Fresh (a.tag c t b)) :
    ParityShieldPort.depth w.sets w.q w.cs t=0 := by
  have off : ∀ k∈w.cs,w.sets k t=false := fun k m=>
    Bool.eq_false_iff.mpr (fun on=>fr.1 (h.loc.scope _ m _ on))
  generalize w.cs=cs at off ⊢
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [ParityShieldPort.depth,off k List.mem_cons_self,ih
      (fun j m=>off _ (List.mem_cons_of_mem _ m))]
    simp only [Bool.false_eq_true,↓reduceIte]
    grind

variable [DecidableLE P]
theorem Escrow.copyTip (h : Escrow sc u a mark w) (act : a.LiveState sc)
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
  have tip : posted w a c t b t = -a.s.g.h (a.s.mouth c) := ite_eq_left rfl
  have tie := ed.2.2
  change (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _) ↔ (Touch _ _ _ ∧ sep _ _ _ _ _=_ + _)
  rw [cp,w.folderSep a c t b t i,w.folderP,tip,posted,oldPrice fr mi,sepL,sepR,h.bareTip fr]
  apply and_congr Iff.rfl
  unfold height at hr
  grind

omit [DecidableLE P] in
theorem Books.foldPos (w : Books P) (a : Desk F P) (c : Cutout) (t b : Nat)
    (U : Nat→Prop) :
    ((w.folder a c t b).wires (a.clip c t b)).pos U ↔ (w.wires a).pos U := by
  unfold Books.folder
  dsimp only
  cases e : a.s.before c with
  | none => rfl
  | some r =>
    let k := Desk.spare w.cs
    let z := w.attach k (area a c t) (joint a t b r) (posted w a c t b)
    have free : k∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
    change (z.wires (a.clip c t b)).pos _ ↔ _
    have agree (i : Nat) (m : i∈w.cs) : z.sets i=w.sets i ∧ z.q i=w.q i :=
      (Books.atOld free m).2
    constructor
    · rintro ⟨i,mi,p,eq⟩
      rcases List.mem_cons.mp mi with eqi|old
      · subst i
        rw [show z.q k=0 from ite_eq_left rfl] at p
        exact False.elim ((show ¬(0:Lex P)<0 from by intro t;exact t.2 t.1) p)
      rw [(agree _ old).2] at p
      rw [(agree _ old).1] at eq
      exact ⟨i,old,p,eq⟩
    rintro ⟨i,mi,p,eq⟩
    refine ⟨i,List.mem_cons_of_mem k mi,?_,?_⟩
    · rwa [(agree _ mi).2]
    rwa [(agree _ mi).1]

open ParityBR ParityBRUnique
theorem Escrow.image (h : Escrow sc u a mark w) (act : a.LiveState sc)
    {units : ParityUnits.Units a.s.g Nat} (prev : units.prev=a.s.prev)
    (f : Fork units x y c) (fr : a.shelf.Fresh (a.tag c t b)) (st : a.s.before c=some r)
    (live : ∀ j∈L,j∈a.shelf.axes) (inMask : ∀ j∈L,a.s.g.block j∈c.keys a.s.g.block)
    (mi : i∈L) (only : Unique (w.wires a) (holes (r::L) i)) :
    Unique ((w.folder a c t b).wires (a.clip c t b)) (holes (t::L) i) := by
  have ex := (act.oldStem prev f st).2.1
  have old := w.foldPos a c t b
  have copy := fun j m=>h.copyTip act prev f fr st (live j m) (inMask j m)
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

#print axioms sameInterior
#print axioms sameBank
#print axioms scalarCopy
#print axioms tipEntry
#print axioms Books.folderSep
#print axioms Books.folderP
#print axioms Books.sameWire
#print axioms Books.symmetric
#print axioms Network.bareTip
#print axioms Escrow.copyTip
#print axioms Books.foldPos
#print axioms Escrow.image
end PortChart.Exit
