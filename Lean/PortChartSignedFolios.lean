import BoardPositionClip
import PortChartSignedRating

namespace PortChart.Exit.Reopen.Gauge.Mixed
open Lean.Grind ParityCode ParityPrice ParityProjection ParityPeelPass
  ForestLine.Executable Heritage
open ParityShieldPort (depth)
open ParityBud (sep)
open Spine (depths)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w v : Books P}
  {g g' : Tray F} {Z : Disc} {k i j : Nat} {L : List Nat}


open PortController (grand)
open Stack (extend)
open Desk (Response)
variable {routes archive : Nat→List Nat} {x y b t d r : Nat} {c : Cutout}
  {δ : Lex P} {e : Response} {a : Desk F P}

structure Folios (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) : Prop where
  correspon : Corresponds u s.desk
  indexed : PositionedAll sc u s.desk.shelf w
  stored : Stack.Holds sc u s w routes

theorem signedStored (base : Station sc u s w) (even : u.m%2=0) (cab : Cabinet s w)
    (corr : Corresponds u s.desk) (hit : s.desk.meet=some (x,y))
    (fork : Fork base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r) :
    Settled sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b)
      (extend s.desk w c routes) (Desk.spare w.cs) := by
  let a := s.desk
  let k := Desk.spare w.cs
  let out := w.folder a c t b
  have v := base.armed.ready.live
  have raw : (a.clip c t b).shelf.B=a.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag c t b)).1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i m
    rw [extend,ite_eq_left rfl,Stack.bornLabel v] at m
    rw [(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
    exact .inr ⟨v.bound i m.1,m.2.1⟩
  · obtain ⟨sender,member,parent⟩ := fork.root
    have pr : s.desk.s.prev (s.desk.s.g.block c.neck)=some r := parent.trans stem
    have off := (v.book.parent _ _ sender pr).2.2.1
    refine ⟨c.neck,?_⟩
    rw [extend,ite_eq_left rfl,Stack.bornLabel v]
    refine ⟨v.book.candidate sender,member,.inr ?_⟩
    intro eq
    exact off ((congrArg s.desk.s.g.role eq).symm.trans sender)
  · obtain ⟨A,n,p⟩ := v.book.pack (b:=v.family) rfl fork (v.found hit).2.1
    have step : ∀j∈a.s.ls,A j→place out k j := by
      intro j l m
      exact ((scope base even corr fr stem j).mpr ⟨l,(p.area j).mp m⟩).2
    have ne : a.s.before c≠none := fun e=>by rw [show a.s.before c=some r from stem] at e;contradiction
    obtain ⟨m,live,tag,normal⟩ := Stack.repoint n (p.normal ne) step
    rw [←corr.labels,raw,←corr.sign]
    refine ⟨m,?_,normal,?_⟩
    · intro i
      rw [live,p.names,extend,ite_eq_left rfl,Stack.bornLabel v]
    intro i mi
    rw [live] at mi
    have entered := (p.names _).mp mi
    have on := v.bound i entered.1
    have d := freshDocket base cab fork fr
    have paid := initialTip base fork fr stem
    have anchor : start out k=a.s.input (a.s.before c) := by
      rw [←d.fromTip (bornLabel stem)]
      change out.p (tip out k)-depths out (tip out k)=_
      rw [paid.1,paid.2,show a.s.before c=some r from stem,Book.input]
      grind only
    rw [tag,anchor,Stack.oldHeight w fr on]
    rw [show H w i=a.s.g.h i from (base.escrow.ledger.prices i entered.1).symm]
    exact p.price i mi
  intro i inn ex
  rw [extend,ite_eq_left rfl,Stack.bornLabel v]
  exact exposedAt base fork fr stem inn ex

theorem signedLabels (corr : Corresponds u s.desk) (base : Station sc u s w)
    (even : u.m%2=0) (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Corresponds u (s.desk.clip c t b) := by
  let a := s.desk
  have scb : (a.clip c t b).shelf.B=a.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag c t b)).1
  refine ⟨corr.labels,?_ ,?_⟩
  · rw [scb]
    exact corr.sign
  intro l m
  have p := PortLaunch.fullPair (u:=u) even (List.mem_range.mp m)
  have inA : 2*l∈a.shelf.axes := Desk.realAxis
    (base.armed.ready.table.part.subset (bothEnds p).1)
  change (a.s.fold c t b).owner l=(a.s.fold c t b).g.block (2*l)
  rw [(Book.oldAxis fresh inA).2]
  change (if a.s.activeKey c (a.s.owner l) then a.s.tipKey c else a.s.owner l)=_
  rw [corr.owner l m]
  rfl

theorem sameKey (p : Settled sc u g w routes k) (eq : archive k=routes k) :
    Settled sc u g w archive k := by
  obtain ⟨n,names,normal,price⟩ := p.1.node
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [eq];exact p.1.inner
  · rw [eq];exact p.1.occupied
  · rw [eq];exact ⟨n,names,normal,price⟩
  rw [eq];exact p.2

theorem Folios.inheritKey (p : Folios sc u s w routes) (mk : k∈w.cs)
    (rel : PositionFrame u s.desk.shelf g w v k) (eq : archive k=routes k) :
    (∃Z,Positioned sc u g v k Z) ∧ Settled sc u g v archive k := by
  obtain ⟨z,index⟩ := p.indexed k mk
  exact ⟨⟨z,index.transport rel⟩,sameKey (rel.settled (p.stored k mk)) eq⟩

theorem Folios.clock (p : Folios sc u s w routes) (base : Station sc u s w)
    (even : u.m%2=0) (cab : Cabinet s w) (δ : Lex P) :
    Folios sc u (s.shift δ) (w.tick s.desk s.mark δ) routes := by
  exact ⟨p.correspon.clock _,signedClock base even cab _ p.indexed,
    fun k m=>(PositionFrame.clock base even cab m δ).settled (p.stored k m)⟩

theorem Folios.awake (p : Folios sc u s w routes) (i j : Nat) :
    Folios sc u (s.rising i j) w routes := ⟨p.correspon.awake _ _,p.indexed,p.stored⟩

theorem Folios.afterClip (p : Folios sc u s w routes) (base : Station sc u s w)
    (even : u.m%2=0) (cab : Cabinet s w) (hit : s.desk.meet=some (x,y))
    (fork : Fork base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    ∀k∈(w.folder s.desk c t b).cs,
    (∃Z,Positioned sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b) k Z) ∧
      Settled sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b)
        (extend s.desk w c routes) k := by
  intro k m
  by_cases mk : k∈w.cs
  · exact p.inheritKey mk (PositionFrame.clip even base.escrow.toNetwork
      base.armed.ready.live.book rfl fork fr mk) (Stack.retained mk)
  cases stem : s.desk.s.before c with
  | none =>
    unfold Books.folder at m
    rw [stem] at m
    exact False.elim (mk m)
  | some r =>
    have cs : (w.folder s.desk c t b).cs=Desk.spare w.cs::w.cs := by
      simp [Books.folder,stem,Books.attach]
    rw [cs] at m
    have eq := (List.mem_cons.mp m).resolve_right mk
    subst k
    exact ⟨positionedBorn base even cab p.correspon hit fork fr stem,
      signedStored base even cab p.correspon hit fork fr stem⟩

theorem Folios.respond (p : Folios sc u s w routes) (base : Station sc u s w)
    (even : u.m%2=0) (cab : Cabinet s w) (hit : s.desk.meet=some (x,y))
    (fork : Fork base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (route : s.desk.route s.mark c=e) (law : s.desk.Admissible sc c e) :
    let out : Frontline F P :=
      ⟨e.apply s.desk c t b,e.next s.desk c b s.mark,s.pool⟩
    Folios sc u out (w.respond s.desk c t b e) (extend s.desk w c routes) := by
  cases law with
  | fuse _ =>
    have a := p.afterClip base even cab hit fork fr
    exact ⟨signedLabels p.correspon base even fr,fun k m=>(a k m).1,fun k m=>(a k m).2⟩
  | swing turn _ _ =>
    have tag := Desk.swingRead route
    have a (k : Nat) (m : k∈w.cs) :=
      p.inheritKey m (PositionFrame.swing base turn tag m)
        (Stack.retained (a:=s.desk) (c:=c) (routes:=routes) m)
    exact ⟨⟨p.correspon.labels,p.correspon.sign,p.correspon.owner⟩,
      fun k m=>(a k m).1,fun k m=>(a k m).2⟩
  | scrub direct _ =>
    have tag := scrubEntry base.armed.ready.active route direct
    have a (k : Nat) (m : k∈w.cs) :=
      p.inheritKey m (PositionFrame.scrub base direct tag m)
        (Stack.retained (a:=s.desk) (c:=c) (routes:=routes) m)
    exact ⟨⟨p.correspon.labels,p.correspon.sign,p.correspon.owner⟩,
      fun k m=>(a k m).1,fun k m=>(a k m).2⟩

theorem Folios.fuseAt (p : Folios sc u s w routes) (base : Station sc u s w)
    (even : u.m%2=0) (cab : Cabinet s w) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Folios sc u (s.fuseAt i j t b) (w.fuse s i j t b) (Stack.update s w routes) := by
  have live := base.armed.ready.live
  have fork := live.forkRead hit same
  rw [Stack.update,hit]
  exact p.respond base even cab hit fork fr rfl (live.routed base.armed.ready.active hit fork)

theorem Folios.next (p : Folios sc u s w routes) (base : Station sc u s w)
    (even : u.m%2=0) (cab : Cabinet s w) (step : s.next=some z) :
    Folios sc u z (w.next s) (Stack.update s w routes) := by
  unfold Frontline.next at step
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      rw [Stack.update,m]
      exact p.awake i j
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      exact p.fuseAt base even cab m eq (s.desk.fresh _)
    simp [eq] at step

#print axioms signedStored
#print axioms signedLabels
#print axioms sameKey
#print axioms Folios.inheritKey
#print axioms Folios.clock
#print axioms Folios.awake
#print axioms Folios.afterClip
#print axioms Folios.respond
#print axioms Folios.fuseAt
#print axioms Folios.next
end PortChart.Exit.Reopen.Gauge.Mixed
