import BoardPageAnchor
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityGuard ParitySenderTrack
open SinglePortStart PortController
open Reopen.Gauge.Stack (extend)
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}
namespace Archive

variable (a : Frame sc u s w) (f : Fork a.ready.family x y c) (st : s.desk.s.before c=some r)

variable (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
  (old : RealBank u s w)
local notation "newS" => (bindWord s c t b)
local notation "newW" => (w.folder s.desk c t b)
local notation "spareK" => (Desk.spare w.cs)
variable {store : Nat→Nat→List Nat}


include a st fr old
theorem retained (mj : j∈w.cs) :
    RealPages u (bindWord s c t b) (w.folder s.desk c t b) j := by
  intro i mi hit
  have data := w.pushOld st t b mj
  rw [data.2.1] at hit
  obtain ⟨L,mem,p,occ,q⟩ := old _ mj _ mi hit
  have vol : Volume u s.desk w i (w.stalk j) L :=
    ⟨mem,p.nd,p.axis,fun _ mx=>a.net.loc.block _ mj _ _ (p.inner _ mx) hit,p.real,p.saved,q⟩
  refine Slice.tracked (L:=L) ?_
  unfold Slice.At
  rw [data.2.1,data.2.2]
  exact ⟨vol.hidden a.net mj p.inner fr st,vol.lifted a.net mj p.inner fr st occ,p.inner⟩

include f
theorem newborn
    (post : Station sc u (bindWord s c t b) (w.folder s.desk c t b))
    (cab : Cabinet (bindWord s c t b) (w.folder s.desk c t b))
    (paid : UnderPaid s w c)
    (covered : ∀i,Anchor s c i → HasPage u newS newW spareK i) :
    RealPages u newS newW spareK := by
  intro i mi inside
  have ax := Desk.realAxis (a.table.part.subset mi)
  obtain ⟨cs,mask,_⟩ := w.pushNew st fr
  have mk : spareK∈(newW).cs := by rw [cs];simp
  rw [mask] at inside
  have joined := ((_root_.of_decide_eq_true inside).resolve_left
    (ForestLine.Executable.Shelf.freed fr ax).1).2
  rcases anchored a f st mi joined with direct|⟨j,mj,on,l,spot,anchor⟩
  · exact covered _ direct
  have key : j∈(newW).cs := by rw [cs];exact List.mem_cons_of_mem _ mj
  have data := w.pushOld st t b mj
  have yes : (newW).sets j i=true := by rw [data.2.1];exact on
  have spot' : (newW).sets j l=true := by rw [data.2.1];exact spot
  have below : Below (newW).sets j spareK := by
    intro z mz
    rw [data.2.1] at mz
    rw [mask]
    exact decide_eq_true (.inr ⟨a.net.loc.scope _ mj _ mz,
      (a.net.loc.block _ mj _ _ mz on).symm ▸ joined⟩)
  have pos : 0<(newW).q j := by
    have oldPos := paid j mj ((a.net.atKey mj on).symm ▸ joined)
    have ne := Nat.ne_of_lt (Desk.spareGt mj)
    simp only [Books.folder,st,Books.attach,credit,ite_eq_right ne]
    exact oldPos
  exact Slice.complete post mk cab key pos below spot' (covered _ anchor)
    (retained a st fr old mj _ mi yes)

theorem maintained
    (post : Station sc u (bindWord s c t b) (w.folder s.desk c t b))
    (cab : Cabinet (bindWord s c t b) (w.folder s.desk c t b))
    (paid : UnderPaid s w c)
    (lib : Library u newS newW (extend s.desk w c routes) store)
    (shoulder : c.i=c.j → HasPage u newS newW spareK (s.desk.s.mouth c)) :
    Archive u newS newW (extend s.desk w c routes) store := by
  refine ⟨lib,?_⟩
  intro j mj
  have cs := (w.pushNew st fr).1
  have keep := mj
  rw [cs] at mj
  rcases List.mem_cons.mp mj with rfl|oldKey
  · apply newborn a f st fr old post cab paid
    intro i anchor
    rcases anchor with active|⟨eq,rfl⟩
    · apply Slice.tracked (lib.stored _ keep i ?_)
      rw [extend,ite_eq_left rfl,Reopen.Gauge.Stack.birth,List.mem_filter]
      exact ⟨a.ready.bound _ active.1,decide_eq_true active⟩
    exact shoulder eq
  exact retained a st fr old oldKey

end Archive

#print axioms Archive.maintained
end PortChart.Exit
