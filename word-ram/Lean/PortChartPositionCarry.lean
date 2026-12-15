import PortChartPositioned
import PortChartExposureBorn

namespace PortChart.Exit.Reopen.Gauge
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

/-- Only the relative dual price inside the old cut is relevant. -/
structure PositionFrame (u : Input F P) (g g' : Tray F) (w v : Books P) (k : Nat) :
    Prop where
  basis : g'.B=g.B
  mask : v.sets k=w.sets k
  child : ∀j, Child v j k ↔ Child w j k
  childMask : ∀j,Child v j k→v.sets j=w.sets j
  total : v.p (tip v k)=w.p (tip w k)
  marked : ∀j, Child v j k → v.p (bud v j)=w.p (bud w j)
  plain : ∀l,Plain u v k l→∀b,v.p (point l b)=w.p (point l b)
  delta : ∀x,v.sets k x=true→H v x-start v k=H w x-start w k
  exposed : ∀x,v.sets k x=true→Gauge.exposed g' v k x→Gauge.exposed g w k x

theorem Positioned.transport (old : Positioned sc u g w k Z)
    (v' : PositionFrame u g g' w v k) : Positioned sc u g' v k Z := by
  have ground : Ground u v k=Ground u w k := by
    funext l
    unfold Ground
    rw [v'.mask]
  refine ⟨⟨by rw [v'.basis,ground]; exact old.fact.chart,
    by rw [v'.total]; exact old.fact.total,?_,?_⟩,?_⟩
  · intro j q
    obtain ⟨use,slot,fee⟩ := old.fact.marked j ((v'.child j).mp q)
    refine ⟨use,?_,?_⟩
    · rw [ground]
      intro l
      rw [slot]
      unfold Ground
      rw [v'.childMask j q]
    unfold Charge at fee ⊢
    rw [v'.marked j q,v'.total]
    exact fee
  · intro l q
    have q' : Plain u w k l := by
      refine ⟨ground ▸ q.1,?_⟩
      intro j h
      have hn := (v'.child j).mpr h
      rw [←v'.childMask j hn]
      exact q.2 j hn
    obtain ⟨use,slot,fee⟩ := old.fact.plain l q'
    refine ⟨use,by rw [ground]; exact slot,?_⟩
    unfold Charge at fee ⊢
    rw [v'.plain l q _,v'.total]
    exact fee
  intro x hx ex
  have applyOld := old.exposed x (v'.mask ▸ hx) (v'.exposed x hx ex)
  unfold Admits at applyOld ⊢
  rw [v'.basis,ground,v'.delta x hx]
  exact applyOld

theorem positionedPass (old : Positioned sc u s.desk.shelf w k Z)
    (mk : k∈w.cs) (trail : Sweeper.Pass sc u w s L z) :
    Positioned sc u z.desk.shelf w k Z := by
  refine ⟨?_,fun _ inK ex=>?_⟩
  · rw [trail.structural.2.2.2.2.1]
    exact old.fact
  rw [trail.structural.2.2.2.2.1]
  exact old.exposed _ inK (exposedPass trail mk inK ex)

theorem insideVelocity (base : OpenPhase sc u s w) (mk : k∈w.cs)
    (inn : w.sets k i=true) (δ : Lex P) : velocity s.desk s.mark δ i=0 := by
  obtain ⟨d,key⟩ := base.base.ports.cover _ mk
  have net := base.base.escrow.toNetwork
  have neq : i≠d := fun eq=>Bool.false_ne_true (((net.marks _ _ key).2.2 _ mk).symm.trans (eq ▸ inn))
  unfold velocity
  rw [←net.atKey mk inn,key]
  dsimp only
  exact ite_eq_right neq

theorem DockClock (a : Docket w) (δ : Lex P) : Docket (w.tick s.desk s.mark δ) := by
  refine ⟨⟨a.shape.lam,a.shape.order⟩,a.nd,a.own,?_⟩
  intro j hj
  change (w.p (w.link j).1 + velocity s.desk s.mark δ (w.link j).1) +
    (w.p (w.link j).2 + velocity s.desk s.mark δ (w.link j).2) = w.q j + (_ + _)
  have h := a.due j hj
  grind only

theorem diffRead (a : Docket w) (mk : k∈w.cs) (inn : w.sets k i=true) :
    H w i-start w k=w.p i-w.p (tip w k)-sep w.sets w.q w.cs (tip w k) i := by
  rw [←a.fromTip mk,a.inside mk inn]
  change w.p i-depths w i-(w.p (tip w k)-depths w (tip w k))=_
  grind only

theorem clockSep (base : OpenPhase sc u s w) (mk : k∈w.cs)
    (a : Docket w) (inn : w.sets k i=true) (δ : Lex P) :
    let v := w.tick s.desk s.mark δ
    sep v.sets v.q v.cs (tip w k) i=sep w.sets w.q w.cs (tip w k) i := by
  change sep w.sets (w.tick s.desk s.mark δ).q w.cs (tip w k) i=sep w.sets w.q w.cs (tip w k) i
  have ni := (a.both mk).1
  by_cases h : tip w k=i
  · rw [h]
    have h₁ := (DockClock (s:=s) a δ).inside mk inn
    have h₂ := a.inside mk inn
    change sep w.sets (w.tick s.desk s.mark δ).q w.cs i i = _
    change sep w.sets (w.tick s.desk s.mark δ).q w.cs (tip w k) i= _ at h₁
    change sep w.sets (w.tick s.desk s.mark δ).q w.cs (tip w k) i =
      depths (w.tick s.desk s.mark δ) i-depths (w.tick s.desk s.mark δ) (tip w k) at h₁
    rw [h] at h₁ h₂
    rw [h₁,h₂]
    grind
  have net := base.base.escrow.toNetwork
  obtain ⟨d,key⟩ := base.base.ports.cover _ mk
  have eqx := net.atKey mk ni
  have eqy := net.atKey mk inn
  have same := base.base.ports.innerCost net (net.loc.scope _ mk _ ni) (net.loc.scope _ mk _ inn)
    (eqx ▸ key) (eqx.symm.trans eqy) h δ
  rw [same,insideVelocity base mk ni δ,insideVelocity base mk inn δ]
  grind

#print axioms positionedPass
#print axioms clockSep

theorem childBudInside (a : Docket w) (mk : k∈w.cs) (c : Child w j k) :
    w.sets k (bud w j)=true := by
  have h := c.below _ (a.both c.key).1
  have same : w.sets k (bud w j)=w.sets k (tip w j) :=
    Classical.byContradiction (fun ne=>c.ne ((a.door c.key mk).mp ne).symm)
  exact same.trans h

theorem pointInside (base : OpenPhase sc u s w) (mk : k∈w.cs)
    {l : Nat} (gr : Ground u w k l) (b : Bool) : w.sets k (point l b)=true := by
  have n := realBound base.even gr.1
  have pair : ParityCode.pair l∈graph u := PortLaunch.fullPair base.even (by omega)
  cases b
  · exact (base.base.escrow.real _ mk _ pair).symm.trans gr.2
  exact gr.2

theorem positionedClock (old : Positioned sc u s.desk.shelf w k Z)
    (base : OpenPhase sc u s w) (cab : Cabinet s w) (mk : k∈w.cs) (δ : Lex P) :
    Positioned sc u (s.shift δ).desk.shelf (w.tick s.desk s.mark δ) k Z := by
  let v := w.tick s.desk s.mark δ
  have d : Docket w := ⟨cab.top,base.base.escrow.unique,base.base.escrow.own,base.base.escrow.due⟩
  have fixP (i : Nat) (on : w.sets k i=true) : v.p i=w.p i := by
    change w.p i+velocity s.desk s.mark δ i=_
    rw [insideVelocity base mk on]
    grind
  have kids (i : Nat) : Child v i k ↔ Child w i k := by
    constructor <;> intro h <;> exact ⟨h.key,h.ne,h.below,h.direct⟩
  refine old.transport ⟨rfl,rfl,kids,fun _ _=>rfl,fixP _ (d.both mk).1,
    fun j c=>fixP _ (childBudInside d mk ((kids j).mp c)),
    fun l p b=>fixP _ (pointInside base mk p.1 b),?_,?_⟩
  · intro i on
    rw [diffRead (DockClock (s:=s) d δ) mk on,diffRead d mk on]
    change v.p i-v.p (tip w k)-sep w.sets v.q w.cs (tip w k) i=_
    have hSep : sep w.sets v.q w.cs (tip w k) i=sep w.sets w.q w.cs (tip w k) i := clockSep base mk d on δ
    rw [hSep,fixP _ on,fixP _ (d.both mk).1]
  · exact fun _ _ ex=>ex

variable {c : Cutout} {x y t b : Nat}

theorem folderKeys :
    (w.folder s.desk c t b).cs=w.cs ∨
      (w.folder s.desk c t b).cs=Desk.spare w.cs::w.cs := by
  unfold Books.folder
  split
  · exact .inl rfl
  exact .inr rfl

theorem retainedKeys (mk : k∈w.cs) :
    k∈(w.folder s.desk c t b).cs :=
  (folderKeys (w:=w) (s:=s) (c:=c) (t:=t) (b:=b)).elim
    (fun h=>h.symm ▸ mk) (fun h=>h.symm ▸ List.mem_cons_of_mem _ mk)

theorem folderDepth (i : Nat) :
    depths (w.folder s.desk c t b) i=depths w i := by
  unfold Books.folder
  split
  · rfl
  change depth (widen w.sets (Desk.spare w.cs) (area s.desk c t))
    (credit w.q (Desk.spare w.cs)) (Desk.spare w.cs::w.cs) i=_
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  rw [depth,(extendMetrics (q:=w.q) (S:=w.sets) free (area s.desk c t) i i).2,credit,ite_eq_left rfl]
  change (if _ then 0 else 0) + depth w.sets w.q w.cs i = depth w.sets w.q w.cs i
  split <;> grind

theorem positionedFold (old : Positioned sc u s.desk.shelf w k Z)
    (base : OpenPhase sc u s w) (fork : Fork base.base.armed.ready.live.family x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (mk : k∈w.cs) :
    Positioned sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b) k Z := by
  let v := w.folder s.desk c t b
  let net := base.base.escrow.toNetwork
  have shelfBasis : (s.desk.clip c t b).shelf.B=s.desk.shelf.B := (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag c t b)).1
  have read (l : Nat) (ml : l∈w.cs) : v.sets l=w.sets l ∧ v.link l=w.link l := folderOld ml
  have tp (l : Nat) (ml : l∈w.cs) : tip v l=tip w l := by
    unfold tip
    rw [(read l ml).1,(read l ml).2]
  have bd (l : Nat) (ml : l∈w.cs) : bud v l=bud w l := by
    unfold bud
    rw [(read l ml).1,(read l ml).2]
  have budAxis (j : Nat) (mj : j∈w.cs) : bud w j∈s.desk.shelf.axes := by
    obtain ⟨a,b⟩ := net.axes mj
    unfold bud
    split
    · exact b
    exact a
  have price (i : Nat) (mi : i∈s.desk.shelf.axes) : v.p i=w.p i := by
    have eq : v.p=install w.p s.desk.s.g.h (s.desk.tag c t b) := by
      unfold v Books.folder
      split <;> rfl
    rw [eq]
    exact oldPrice fresh mi
  have dm : ¬ParityConnectGate.Below v.sets (Desk.spare w.cs) k ∨ v.cs=w.cs := by
    cases stem : s.desk.s.before c with
    | none =>
      refine .inr ?_
      change (w.folder s.desk c t b).cs=_
      rw [Books.folder,stem]
    | some r =>
      apply Or.inl
      intro sub
      have m := (bornData (w:=w) fresh stem).1
      have tIn : v.sets (Desk.spare w.cs) t=true := by rw [m];exact atTip _ _ _
      exact fresh.1 (net.loc.scope _ mk _ ((read k mk).1 ▸ sub _ tIn))
  have oldKey (l : Nat) (ml : l∈v.cs) (sub : ParityConnectGate.Below v.sets l k) : l∈w.cs := by
    rcases dm with no|same
    · rcases folderKeys (w:=w) (s:=s) (c:=c) (t:=t) (b:=b) with same|fresh
      · exact same ▸ ml
      have new : l∈Desk.spare w.cs::w.cs := fresh ▸ ml
      rcases List.mem_cons.mp new with h|h
      · subst l
        exact False.elim (no sub)
      exact h
    exact same ▸ ml
  have cf (j : Nat) : Child v j k ↔ Child w j k := by
    constructor
    · intro ch
      have old := oldKey j ch.key ch.below
      refine ⟨old,ch.ne,?_,?_⟩
      · intro i
        rw [←(read j old).1,←(read k mk).1]
        exact ch.below i
      intro l ml x y
      apply ch.direct l (retainedKeys ml)
      · intro i
        rw [(read j old).1,(read l ml).1]
        exact x i
      intro i
      rw [(read l ml).1,(read k mk).1]
      exact y i
    intro ch
    refine ⟨retainedKeys ch.key,ch.ne,?_,?_⟩
    · intro i
      rw [(read j ch.key).1,(read k mk).1]
      exact ch.below i
    intro l ml x sub
    have old := oldKey l ml sub
    apply ch.direct l old
    · intro i
      rw [←(read j ch.key).1,←(read l old).1]
      exact x i
    intro i
    rw [←(read l old).1,←(read k mk).1]
    exact sub i
  refine old.transport ⟨shelfBasis,(read k mk).1,cf,fun j ch=>(read j ((cf j).mp ch).key).1,?_,?_,?_,?_,?_⟩
  · rw [tp k mk]
    exact price _ (net.tipData mk).1
  · intro j ch
    have m := ((cf j).mp ch).key
    rw [bd j m]
    exact price _ (budAxis j m)
  · intro l h q
    apply price
    apply net.loc.scope _ mk
    apply pointInside base mk _ q
    exact ⟨h.1.1,(read k mk).1 ▸ h.1.2⟩
  · intro i h
    have on : w.sets k i=true := (read k mk).1 ▸ h
    unfold H start ancestorPay ParityProgressWitness.height
    change v.p i-depths v i-(-(v.p (bud v k)-depths v (bud v k))-
      (depths v (bud v k)+depths v (bud v k)))=_
    rw [bd k mk,price _ (net.loc.scope _ mk _ on),price _ (budAxis k mk),folderDepth,folderDepth]
    rfl
  intro i h ex
  exact exposedFold base fork fresh mk ((read k mk).1 ▸ h) ex

#print axioms positionedClock
#print axioms positionedFold

theorem positionedAwake (old : Positioned sc u s.desk.shelf w k Z) (i j : Nat) :
    Positioned sc u (s.rising i j).desk.shelf w k Z := old

theorem positionedFolder
    (old : PositionedAll sc u s.desk.shelf w)
    (base : OpenPhase sc u s w) (fork : Fork base.base.armed.ready.live.family x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b))
    (born : ∀r,s.desk.s.before c=some r→∃ Z,
      Positioned sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b) (Desk.spare w.cs) Z) :
    PositionedAll sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b) := by
  intro k mk
  by_cases prev : k∈w.cs
  · obtain ⟨z,h⟩ := old k prev
    exact ⟨z,positionedFold h base fork fresh prev⟩
  cases stem : s.desk.s.before c with
  | none =>
    unfold Books.folder at mk
    rw [stem] at mk
    exact False.elim (prev mk)
  | some r =>
    have cs : (w.folder s.desk c t b).cs=Desk.spare w.cs::w.cs := by
      simp [Books.folder,stem,Books.attach]
    rw [cs] at mk
    have e := (List.mem_cons.mp mk).resolve_right prev
    subst k
    exact born r stem

def PositionBirth (sc : Scalars P) (u : Input F P) :=
  ∀ {s : Frontline F P} {w : Books P} {i j r : Nat},
  ∀ (_base : OpenPhase sc u s w), Cabinet s w → Season s w → Sweeper.Clear s →
  PositionedAll sc u s.desk.shelf w →
  s.desk.meet=some (i,j) → s.desk.ancestorAt i=s.desk.ancestorAt j →
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  s.desk.s.before c=some r→∃ Z,
    Positioned sc u (s.desk.clip c t (t+1)).shelf (w.folder s.desk c t (t+1)) (Desk.spare w.cs) Z

theorem positionedStep (old : PositionedAll sc u s.desk.shelf w)
    (base : OpenPhase sc u s w) (cab : Cabinet s w) (season : Season s w)
    (clear : Sweeper.Clear s) (step : s.next=some z) (birth : PositionBirth sc u) :
    PositionedAll sc u z.desk.shelf (w.next s) := by
  unfold Frontline.next at step
  unfold Books.next
  cases hit : s.desk.meet with
  | none =>
    rw [hit] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact old
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [hit] at step
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (clear.structural base hit same).1
      change PositionedAll sc u (how.apply s.desk c t (t+1)).shelf
        (w.respond s.desk c t (t+1) how)
      rw [resp]
      exact positionedFolder old base (base.base.armed.ready.live.forkRead hit same)
        (s.desk.fresh c) (fun _ st=>birth base cab season clear old hit same st)
    simp [same] at step

def positions (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (_ : Unit) :=
  PositionedAll sc u s.desk.shelf w

theorem positionHook (birth : PositionBirth sc u) :
    Sweeper.Hook sc u (fun _ _ (z : Unit)=>z) (positions sc u) :=
  ⟨fun base cab _ old _ _ _ k mk =>
    let ⟨z,p⟩ := old k mk
    ⟨z,positionedClock p base cab mk _⟩,
  fun base cab season old clear step=>positionedStep old base cab season clear step birth,
  fun _ _ _ old trail k mk =>
    let ⟨z,p⟩ := old k mk
    ⟨z,positionedPass p mk trail⟩⟩

#print axioms positionedStep
#print axioms positionHook
end PortChart.Exit.Reopen.Gauge
