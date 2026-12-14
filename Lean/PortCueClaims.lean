import PortCueCursor
import PortPulseRetire

/-! Preserve *logical* live sparse claims through the actual fold's
two-axis retirement sequence. An automatic factor flush does not
affect these claims. Marks of every donor that the fold absorbs occur
in the exact physical retirement stream. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice
open PortChart.Exit (Network Books)
open PortChart.Exit.Sweeper
open PortChart.Exit.Sweeper.Evict (Stable donors)
open ForestLine.Executable
open ForestLine.Executable.Desk (Response)
open FiveStoreLayout (Book record)
open FiveStore (Op)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4700000
set_option maxRecDepth 6700

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {a : Desk F P} {mark : Nat→Option Nat} {c : Cutout} {t b : Nat}
  {q : Book} {ds : List Nat}

def Anchors (a : Desk F P) (mark : Nat→Option Nat) (lines : FiveStoreLayout.Claims) :=
  ∀ p∈lines,(p.1∈a.shelf.axes ∧ mark (a.s.g.block p.1)=some p.1) ∧
    ∀i∈p.2,Stable a mark i p.1

structure ActiveClaims (a : Desk F P) (mark : Nat→Option Nat) (q : Book) : Prop where
  rows : Anchors a mark q.left
  cols : Anchors a mark q.right

theorem ActiveClaims.empty : ActiveClaims a mark FiveStoreLayout.empty :=
  ⟨(fun _ h=>nomatch h),(fun _ h=>nomatch h)⟩

theorem ActiveClaims.forget (h : ActiveClaims a mark q) :
    ClaimOwners q (PortOwnership.Named a.s.g.block mark) := by
  exact ⟨⟨fun p mp _ i=>((h.rows p mp).2 _ i).2,
      fun p mp=>PortOwnership.free (h.rows p mp).1.2⟩,
    ⟨fun p mp _ i=>((h.cols p mp).2 _ i).2,
      fun p mp=>PortOwnership.free (h.cols p mp).1.2⟩⟩

theorem retireShape (q : Book) (ds : List Nat) :
    (PortPulseRetire.ops F ds).foldl record q=
      ⟨q.left.filter (fun p=>decide (p.1∉ds)),q.right.filter (fun p=>decide (p.1∉ds))⟩ := by
  induction ds generalizing q with
  | nil =>
    cases q
    simp [PortPulseRetire.ops]
    exact ⟨(List.filter_eq_self.mpr (fun _ _=>rfl)).symm,(List.filter_eq_self.mpr (fun _ _=>rfl)).symm⟩
  | cons d ds ih =>
    change (PortPulseRetire.ops F ds).foldl record
      (record (record q (.retireRow d)) (.retireCol d))=_
    rw [ih]
    simp only [record,FiveStoreLayout.removeBud,List.filter_filter]
    congr 1 <;> apply List.filter_congr <;> intro p _ <;>
      simp only [List.mem_cons,decide_not, Bool.decide_or] <;> cases h : (decide (p.1=d)) <;>
      cases k : (decide (p.1∈ds)) <;> simp_all

theorem reshapeAnchors (h : Anchors a mark q.left)
    (fresh : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b) :
    Anchors (a.clip c t b) (Response.fuse.next a c b mark)
      (q.left.filter (fun p=>decide (p.1∉donors a mark c))) := by
  intro p mp
  obtain ⟨old,keep⟩ := List.mem_filter.mp mp
  have no := decide_eq_true_eq.mp keep
  have anchor := (h p old).1
  have off : ¬a.s.activeKey c (a.s.g.block p.1) := fun m=>
    no (List.mem_filterMap.mpr ⟨_,m,anchor.2⟩)
  refine ⟨⟨Shelf.axisRead.mpr (.inl anchor.1),?_⟩,?_⟩
  · rw [(PortChart.Exit.Band.untouched (mark:=mark) fresh plan anchor.1 off).1,
        PortChart.Exit.Band.retained plan off]
    exact anchor.2
  exact fun i mi=>PortChart.Exit.Sweeper.Evict.inactive fresh plan ((h p old).2 i mi) no

theorem ActiveClaims.fold (h : ActiveClaims a mark q)
    (fresh : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b) :
    ActiveClaims (a.clip c t b) (Response.fuse.next a c b mark)
      ((PortPulseRetire.ops F (donors a mark c)).foldl record q) := by
  rw [retireShape]
  exact ⟨reshapeAnchors h.rows fresh plan,reshapeAnchors (q:=⟨q.right,[]⟩) h.cols fresh plan⟩

theorem ActiveClaims.add (old : ActiveClaims a mark q)
    (b : FiveRoundsWork.Batch)
    (owner : b.d∈a.shelf.axes ∧ mark (a.s.g.block b.d)=some b.d)
    (targets : ∀i∈b.body,Stable a mark i b.d) :
    ActiveClaims a mark (record q (opcode F b)) := by
  have add (xs : FiveStoreLayout.Claims) (h : Anchors a mark xs) :
      Anchors a mark ((b.d,b.body)::xs) := by
    intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · exact ⟨owner,targets⟩
    exact h j m
  obtain ⟨side,r,d,body⟩ := b
  cases side
  · exact ⟨old.rows,add _ old.cols⟩
  exact ⟨add _ old.rows,old.cols⟩

theorem ActiveClaims.sweep {bs : List FiveRoundsWork.Batch} (old : ActiveClaims a mark q)
    (legal : ∀ b∈bs,(b.d∈a.shelf.axes ∧ mark (a.s.g.block b.d)=some b.d) ∧
      ∀i∈b.body,Stable a mark i b.d) :
    ActiveClaims a mark ((bs.map (opcode F)).foldl record q) := by
  induction bs generalizing q with
  | nil => exact old
  | cons b bs ih =>
    exact ih (old.add b (legal _ List.mem_cons_self).1 (legal _ List.mem_cons_self).2)
      (fun _ m=>legal _ (List.mem_cons_of_mem _ m))

variable [Std.IsLinearOrder P] [OrderedAdd P] {cs : List Cue}

theorem activeBatch (h : PortChart.Exit.Station sc u s w)
    (scope : ∀e∈deck s (order s),e.Legal N) {b : FiveRoundsWork.Batch}
    (m : b∈packets (donorList N s (deck s (order s))) (deck s (order s))) :
    (b.d∈s.desk.shelf.axes ∧ s.mark (s.desk.s.g.block b.d)=some b.d) ∧
    ∀i∈b.body,Stable s.desk s.mark i b.d := by
  let es := deck s (order s)
  have spec := donorsOrdered s es N scope
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,me,mark⟩ := spec.real _ md
  have valid := actualMarks h me
  have own := h.escrow.marks _ _ valid
  refine ⟨⟨mark ▸ own.1,mark ▸ valid⟩,?_⟩
  intro i mi
  obtain ⟨x,mx,e⟩ := List.mem_map.mp mi
  obtain ⟨xIn,xd⟩ := inOwned.mp mx
  have rep := facts h
  have p := (rep.roles _ xIn)
  have legal := h.armed.ready.live.live p.2
  have old := actualMarks h xIn
  refine ⟨e ▸ legal,?_⟩
  refine ⟨fun q=>p.1 (e.trans (q.trans xd.symm) ▸ p.2),?_⟩
  rw [←e,←rep.block _ xIn,old,xd]
  rfl

theorem activeAfter (h : PortChart.Exit.Station sc u s w)
    (scope : ∀e∈deck s (order s),e.Legal N) (old : ActiveClaims s.desk s.mark q) :
    ActiveClaims s.desk s.mark
      (((packets (donorList N s (deck s (order s))) (deck s (order s))).map (opcode F)).foldl record q) :=
  old.sweep (fun _ m=>activeBatch h scope m)

theorem ActiveClaims.rank (h : ActiveClaims a mark q) (v x : Nat→F) :
    ActiveClaims a mark (record q (.rank v x)) := h

theorem ActiveClaims.awake (h : ActiveClaims s.desk s.mark q) (i j : Nat) :
    ActiveClaims (s.rising i j).desk (s.rising i j).mark q :=
  ⟨fun _ m=>h.rows _ m,fun _ m=>h.cols _ m⟩

theorem ActiveClaims.shift (h : ActiveClaims s.desk s.mark q) (δ : Lex P) :
    ActiveClaims (s.shift δ).desk (s.shift δ).mark q :=
  ⟨fun _ m=>h.rows _ m,fun _ m=>h.cols _ m⟩

theorem ActiveClaims.pass (h : ActiveClaims s.desk s.mark q)
    {z : Frontline F P} {xs : List Nat} (p : Pass sc u w s xs z) :
    ActiveClaims z.desk z.mark q := by
  obtain ⟨book,key,_,axis,_⟩ := p.structural
  have reads : ∀ collection,Anchors s.desk s.mark collection→Anchors z.desk z.mark collection := by
    intro collection prev
    unfold Anchors Stable PortChart.Exit.owns
    rw [axis,book,key]
    exact prev
  exact ⟨reads _ h.rows,reads _ h.cols⟩

#print axioms retireShape
#print axioms ActiveClaims.fold
end PortCue
