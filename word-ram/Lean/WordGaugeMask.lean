import WordGaugeHistory
import WordSenderIdle
/-! A marked waiting block cannot be an in-phase created cut. This
tracks physical masks and links through all debits, including a latch
that immediately reallocates the retired numeric identifier. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

variable {w₀ W : Books P}

def Inherited (w₀ : Books P) (s : Frontline F P) (w : Books P) :=
  ∀k∈w.cs, ¬Sealed s w k → k∈w₀.cs ∧ w.sets k=w₀.sets k ∧ w.link k=w₀.link k

theorem start (s : Frontline F P) (w : Books P) : Inherited w s w :=
  fun _ m _=>⟨m,rfl,rfl⟩

def InPlace (w W : Books P) :=
  ∀k∈w.cs,W.sets k=w.sets k ∧ W.link k=w.link k

theorem bornAt {r : Nat} (stem : s.desk.s.before c=some r)
    (m : k∈(w.folder s.desk c t d).cs)
    (open0 : ¬Sealed (latch s c t d) (w.folder s.desk c t d) k) :
    k∈w.cs := by
  have eq : (w.folder s.desk c t d).cs=Desk.spare w.cs::w.cs := by
    unfold Books.folder;rw [stem];rfl
  rw [eq,List.mem_cons] at m
  exact m.resolve_left (fun e=>open0 (e.symm ▸ Sealed.born stem t d w))

theorem unchanged (s : Frontline F P) (c : Cutout) (w : Books P) (t d : Nat) :
    InPlace w (w.folder s.desk c t d) := by
  intro k m
  unfold Books.folder
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  next r _ =>
    have free : Desk.spare w.cs∉w.cs := fun h=>Nat.lt_irrefl _ (Desk.spareGt h)
    have z := Books.atOld (z:=joint s.desk t d r) (U:=area s.desk c t)
      (p:=install w.p s.desk.s.g.h (s.desk.tag c t d)) free m
    exact ⟨z.2.1,z.1⟩

theorem joinAt (s : Frontline F P) (i j t d : Nat) (w : Books P) :
    InPlace w (w.fuse s i j t d) := by
  unfold Books.fuse
  dsimp only
  cases s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse => exact unchanged _ _ _ _ _
  | scrub | swing => exact fun _ _=>⟨rfl,rfl⟩

theorem editAt (s : Frontline F P) (w : Books P) : InPlace w (w.next s) := by
  unfold Books.next
  cases s.desk.meet with
  | none => exact fun _ _=>⟨rfl,rfl⟩
  | some e => exact joinAt _ _ _ _ _ _

theorem inheritAt (h : Inherited w₀ s w) (keep : ∀k,Sealed s w k→Sealed v W k)
    (born : W.cs=w.cs ∨ (W.cs=Desk.spare w.cs::w.cs ∧ Sealed v W (Desk.spare w.cs)))
    (same : InPlace w W) : Inherited w₀ v W := by
  intro k m off
  have old : k∈w.cs := by
    rcases born with e|⟨e,sealed⟩
    · rwa [e] at m
    rw [e,List.mem_cons] at m
    exact m.resolve_left (fun n=>off (n.symm ▸ sealed))
  obtain ⟨a,b,c⟩:=h k old (fun v=>off (keep k v))
  exact ⟨a,(same k old).1.trans b,(same k old).2.trans c⟩

theorem sweptInherit {L : List Nat} (tr : Sweeper.Pass sc u w s L v) (h : Inherited w₀ s w) :
    Inherited w₀ v w := by
  unfold Inherited Sealed
  rw [tr.structural.1,tr.structural.2.1]
  exact h

theorem advance (p : Debit a D y E b) (h : Inherited w₀ x.line x.book) :
    Inherited w₀ y.line y.book := by
  have st := a.state.mounted.st
  cases p.event with
  | edit sel _ => exact inheritAt h (fun _ u=>u.next st sel) (a.state.edited sel) (editAt _ _)
  | @join i j t d E hit same fr _ =>
    exact inheritAt h (fun _ u=>u.fuseAt st hit same fr) (Sealed.bornCase st hit same t d)
      (joinAt _ _ _ _ _ _)
  | rise _ hit =>
    exact fun k m off=>h k m (fun e=>off (e.wake st hit))
  | pulse _ tr _ _ => exact fun k m off=>sweptInherit tr h k m off
  | @release δ l q t d k E closed trail clean same names evt cap old paid =>
    have prior := sweptInherit trail h
    let rest := Station.forgetKey (x.book.tick x.pre.line.desk x.pre.line.mark δ) k
    change Inherited w₀ q.result.front q.result.book
    intro j m off
    have back : j∈rest.cs ∧ q.result.book.sets j=rest.sets j ∧ q.result.book.link j=rest.link j := by
      obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,hot⟩ := old.split.detail
      cases c : q.result.spent with
      | false =>
        rw [(cold c).2.1] at m ⊢
        exact ⟨m,rfl,rfl⟩
      | true =>
        obtain ⟨_,stem,_,front,book,_⟩ := hot c
        rw [front,book] at off
        rw [book] at m ⊢
        have old' := bornAt stem m off
        exact ⟨old',unchanged pre _ rest t d j old'⟩
    have old' : j∈x.book.cs := List.mem_of_mem_erase back.1
    obtain ⟨m0,ms,ml⟩:=prior j old' (fun f=>off (f.release old evt same names))
    exact ⟨m0,back.2.1.trans ms,back.2.2.trans ml⟩

theorem stalkUnique (a : Ready sc u x) (m : i∈x.book.cs) (n : j∈x.book.cs)
    (e : x.book.stalk i=x.book.stalk j) : i=j :=
  Escorts.keyApart (Archive.Frame.live a.state.mounted.st) m n e

open ParityBud
theorem fixedMask (a : Ready sc u x) (h : Inherited w₀ x.line x.book)
    (mi : i∈x.line.desk.shelf.axes) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d) :
    ∃k∈w₀.cs, w₀.stalk k=d ∧ ∀l<grand u,
      x.line.desk.s.owner l=x.line.desk.s.g.block i ↔ w₀.sets k (2*l)=true := by
  have st := a.state.mounted.st
  have z := WordRelative.Signed.leaf a.state.toRoundInvariant mi idle own
  obtain ⟨k,mk,eq,_,cover⟩:=Gauge.Signed.markTop st own
  change x.book.stalk k=d at eq
  have marker := st.escrow.marks _ _ own
  have id := (st.escrow.toNetwork.stalk mk).2.1
  rw [eq] at id
  have live : ¬Sealed x.line x.book k := by
    rintro ⟨_,e,me,minus⟩
    have de := Option.some.inj (own.symm.trans ((congrArg x.line.mark
      (marker.2.1.symm.trans id)).trans me))
    exact Role.noConfusion (z.1.symm.trans ((congrArg x.line.desk.s.g.role de).trans minus))
  obtain ⟨m,s,l⟩:=h k mk live
  refine ⟨k,m,by unfold Books.stalk at eq ⊢;rwa [s,l] at eq,?_⟩
  intro j mj
  have line := PortLaunch.fullPair a.state.even mj
  have bare := bothEnds line
  have u₁ : 2*j∈x.line.desk.shelf.axes := Desk.realAxis (st.armed.ready.table.part.subset bare.1)
  have off : 2*j≠d := by
    intro e
    have sep := (List.nodup_append.mp (st.rowOrder.nodup_iff.mp st.armed.ready.table.sparse.1)).2.2
    have dummy : d∈ends x.book.ds := by
      rw [←eq]
      apply ParityTight.ends_iff.mpr
      refine ⟨x.book.link k,List.mem_map_of_mem mk,?_⟩
      unfold Books.stalk
      split <;> simp
    exact sep _ bare.1 _ dummy e
  rw [a.state.folios.correspon.owner j (List.mem_range.mpr mj),←s,cover _ u₁]
  exact ⟨fun g=>⟨g,off⟩,And.left⟩

#print axioms advance
#print axioms fixedMask
end WordOrbit.Raw

