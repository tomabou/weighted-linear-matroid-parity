import PortChartLatchNaming

namespace PortChart.Exit.Reopen.Gauge.Latch
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {β d : Bool} {t b : Nat} {f : Cutout} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
open Spool

/-- An old unit is addressed physically by its inactive entrance unless
its bud is currently the sender. Then it is addressed by the bud itself. -/
def recipient (s : Frontline F P) (D : Nat) : Nat :=
  (s.mark D).getD (s.desk.s.gate D)
theorem scope (base : Turnstile sc u s w) (even : u.m%2=0) (corr : Corresponds u s.desk)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) (l : Nat) :
    Ground u (w.folder s.desk f t b) (Desk.spare w.cs) l ↔
      l∈s.desk.s.ls ∧ s.desk.s.owner l∈f.keys s.desk.s.g.block := by
  rw [corr.labels,Ground,(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
  constructor
  · rintro ⟨on,inside⟩
    have m : l∈List.range (grand u) := by
      have := realBound even on
      rw [List.mem_range]
      omega
    have axis : 2*l∈s.desk.shelf.axes := Desk.realAxis (base.table.part.subset on)
    rw [corr.owner l m]
    exact ⟨m,(inside.resolve_left (Shelf.freed fr axis).1).2⟩
  rintro ⟨m,inK⟩
  have on := groundLine even m
  rw [corr.owner l m] at inK
  exact ⟨on,.inr ⟨Desk.realAxis (base.table.part.subset on),inK⟩⟩


theorem initialTip (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    let v := w.folder s.desk f t b
    let top := tip v (Desk.spare w.cs)
    v.p top=s.desk.s.g.h r ∧ depths v top=0 := by
  let v := w.folder s.desk f t b
  let top := tip v (Desk.spare w.cs)
  have live := base.corner
  obtain ⟨send,_,parent⟩ := fork.root
  have pr : s.desk.s.prev (s.desk.s.g.block f.neck)=some r := parent.trans stem
  have eq := (live.book.parent _ _ send pr).2.2.2
  have ins : v.p=install w.p s.desk.s.g.h (s.desk.tag f t b) := by
    unfold v Books.folder
    split <;> rfl
  intro out y
  dsimp only [out,y]
  rw [bornTip fr stem,folderDepth,ins]
  refine ⟨?_,depthOff w.q w.sets w.cs (fun j m=>Bool.eq_false_iff.mpr
    (fun e=>fr.1 (base.escrow.loc.scope j m _ e)))⟩
  rw [install,ite_eq_left (show t=(s.desk.tag f t b).tip from rfl)]
  change -s.desk.s.g.h (s.desk.s.gate (s.desk.s.g.block f.neck))=s.desk.s.g.h r
  grind only

theorem prior (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (stem : s.desk.s.before f=some r) (m : i∈f.keys s.desk.s.g.block) :
    ∃j p,s.desk.s.g.role j=.plus ∧ s.desk.s.g.block j=i ∧ s.desk.s.prev i=some p := by
  obtain ⟨j,a,b⟩ := fork.points m
  have ne : s.desk.s.prev i≠none := by
    intro z
    have q : s.desk.s.before f=none := (fork.chamber m z).2.2
    rw [stem] at q
    contradiction
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp ne
  exact ⟨j,p,a,b,hp⟩


open ForestLine (Touch)
theorem exposedAt (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (fresh : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (inn : (w.folder s.desk f t b).sets (Desk.spare w.cs) i=true)
    (ex : exposed (s.desk.clip f t b).shelf (w.folder s.desk f t b) (Desk.spare w.cs) i) :
    s.desk.s.keep f i := by
  let a := s.desk
  let d := a.tag f t b
  let live := base.corner
  have ⟨mask,newBud⟩ := bornData (w:=w) fresh stem
  rw [mask] at inn
  obtain ⟨j,jout,touch⟩ := ex
  have jAway : ¬ (area a f t j=true ∨ j=b) := by
    intro h
    apply Bool.false_ne_true (jout.symm.trans (cabin_iff.mpr _))
    rwa [mask,newBud]
  have oj : area a f t j=false := Bool.eq_false_iff.mpr (fun h=>jAway (.inl h))
  have nb : j≠b := fun h=>jAway (.inr h)
  have nt : j≠t := fun h=>jAway (.inl (h.symm ▸ atTip a f t))
  rcases _root_.of_decide_eq_true inn with rfl|⟨im,inside⟩
  · exact False.elim (nb (exposedOutside live.sparse fresh stem oj touch.symm))
  have jm : j∈a.shelf.axes := by
    rcases ForestLine.Executable.Shelf.axisRead.mp (ForestLine.Executable.Shelf.places (ForestLine.Executable.Shelf.sparse live.sparse fresh) touch).2 with h|⟨_,h⟩
    · exact h
    exact (h.elim nt nb).elim
  have jo : a.s.g.block j∉f.keys a.s.g.block := fun h=>jAway (.inl (decide_eq_true (.inr ⟨jm,h⟩)))
  have off : d.inside j=false := Bool.eq_false_iff.mpr (fun h=>jo ((ForestLine.Executable.Shelf.inside fresh jm).mp h))
  obtain ⟨ro,gi,_⟩ := Book.opening live.book rfl fork stem
  have pivot := (live.oldStem rfl fork stem).2.2
  have gm := (ForestLine.Executable.Shelf.places live.sparse pivot).2
  have gon : d.inside (a.s.mouth f)=true := (ForestLine.Executable.Shelf.inside fresh gm).mpr gi
  have ne : i≠a.s.mouth f := fun h=>clipMouth live.sparse fresh stem pivot jm gon off (h ▸ touch)
  obtain ⟨source,same,old⟩ : ∃ z,a.s.g.block z∉f.keys a.s.g.block ∧ Touch a.shelf.M i z := by
    rcases clipSource fresh im stem touch with old|⟨_,old⟩|⟨q,_⟩
    · exact ⟨j,jo,old⟩
    · exact ⟨r,ro,old⟩
    exact False.elim (Bool.false_ne_true (q.symm.trans ((ForestLine.Executable.Shelf.inside fresh im).mpr inside)))
  obtain ⟨v,plus,block⟩ := fork.points inside
  have can := (base.shield.openEdges i source old (fun eq=>same (eq ▸ inside))).resolve_right
    (fun idle=>live.idle i im idle v plus block)
  exact ⟨can,inside,.inr ne⟩


theorem reverseCard (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (turn : recipient s k≠s.desk.s.gate k) :
    ∃n,s.desk.s.Backward sc k (recipient s k) n := by
  obtain ⟨j,p,sj,rfl,pr⟩ := prior base fork stem m
  have fact := base.active j p sj pr
  unfold recipient at turn ⊢
  cases hm : s.mark (s.desk.s.g.block j) with
  | none =>
    rw [hm] at turn
    exact False.elim (turn rfl)
  | some d =>
    rw [hm] at fact turn
    rcases fact.2 with eq|⟨eq,n,e⟩
    · exact False.elim (turn eq.symm)
    subst d
    exact ⟨n,e⟩

theorem oriented (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (turn : recipient s k≠s.desk.s.gate k) :
    Solo s.desk.s k (recipient s k) := by
  obtain ⟨_,q⟩ := reverseCard base fork stem m turn
  exact q.names

theorem unmasked (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block) :
    (∀l∈w.cs,w.sets l (recipient s k)=false) ∧ s.desk.s.candidate (recipient s k)=true := by
  have live := base.corner
  obtain ⟨j,p,sj,eq,pr⟩ := prior base fork stem m
  have a := live.book.entrance sj (show s.desk.s.prev (s.desk.s.g.block j)=some p from by rwa [eq])
  rw [eq] at a
  constructor
  · unfold recipient
    cases hm : s.mark k with
    | none =>
      change ∀l∈w.cs,w.sets l (s.desk.s.gate k)=false
      exact fun _ ml=>base.ports.unmarked base.escrow.toNetwork ((congrArg _ a.2).trans hm) ml
    | some d => exact (base.escrow.marks _ _ hm).2.2
  by_cases n : recipient s k=s.desk.s.gate k
  · rw [n];exact a.1
  exact live.book.candidate (((oriented base fork stem m n) _).mpr rfl).1

theorem feeAt (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (m : i∈f.keys s.desk.s.g.block) :
    let v := w.folder s.desk f t b
    let g := recipient s i
    v.p g=s.desk.s.g.h g ∧ depths v g=0 := by
  let g := recipient s i
  let v := w.folder s.desk f t b
  have a := unmasked base fork stem m
  have axis := base.corner.bound _ a.2
  have e : depths v g=0 := by
    rw [folderDepth]
    exact depthOff w.q w.sets w.cs a.1
  have cost : H v g=s.desk.s.g.h g :=
    (Stack.oldHeight w fr axis).trans (base.escrow.ledger.prices _ a.2).symm
  change v.p g-depths v g=_ at cost
  rw [e] at cost
  exact ⟨by change v.p g=_;grind only,e⟩

theorem positive (base : Turnstile sc u s w)
    (fork : Fork base.corner.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (can : s.desk.s.candidate i=true) (eq : s.desk.s.g.block i=k)
    (inside : i≠recipient s k) :
    ∃g,Good s.desk.s.ls s.desk.s.sign (s.desk.s.Own k) g ∧
      Enc sc (s.desk.s.g.h i+s.desk.s.g.h (recipient s k)) (code g s.desk.s.ls) := by
  by_cases turn : recipient s k=s.desk.s.gate k
  · obtain ⟨j,p,sj,rfl,pr⟩ := prior base fork stem m
    have live := base.corner
    have on := live.bound i can
    have si : s.desk.s.g.role i=.plus := by
      cases flag : s.mark (s.desk.s.g.block j) with
      | none =>
        have ne : i≠s.desk.s.entry j := fun e=>inside (e.trans turn.symm)
        obtain ⟨q,_,pair⟩ := base.plain.tiny _ (live.live sj) flag
        have mj := (pair j (live.live sj)).mp rfl
        have mi := (pair i on).mp eq
        have candidate := live.book.entrance sj pr
        have a : s.desk.s.entry j=q.1 ∨ s.desk.s.entry j=q.2 :=
          (pair _ (live.bound _ candidate.1)).mp candidate.2
        have neq : j≠s.desk.s.entry j := by
          intro same
          apply (live.book.parent _ _ sj pr).2.2.1
          exact (congrArg s.desk.s.g.role same).symm.trans sj
        grind
      | some d =>
        have e : recipient s (s.desk.s.g.block j)=d := by simp [recipient,flag]
        have v := base.ports.sweep _ _ flag i on eq (fun q=>inside (q.trans e.symm)) (.inl can)
        have ng := (live.book.parent _ _ sj pr).2.2.1
        have ni : s.desk.s.g.role (s.desk.s.gate (s.desk.s.g.block j))≠.idle :=
          fun idle=>live.idle _ (live.bound _ (live.book.entrance sj pr).1) idle j sj
            (live.book.entrance sj pr).2.symm
        rw [←e,turn] at v
        cases h : s.desk.s.g.role (s.desk.s.gate (s.desk.s.g.block j)) with
        | plus => exact False.elim (ng h)
        | idle => exact False.elim (ni h)
        | minus => rw [h] at v;exact v
    obtain ⟨g,pay⟩ := salute live.book si (show s.desk.s.prev (s.desk.s.g.block i)=some p from by rwa [eq])
    rw [eq] at g
    have gate := (live.book.parent _ _ sj pr).2.2.2
    rw [turn,show s.desk.s.g.h i + s.desk.s.g.h (s.desk.s.gate (s.desk.s.g.block j))=
      s.desk.s.g.h i - s.desk.s.g.h p by grind only]
    exact ⟨_,g,pay⟩
  obtain ⟨n,q⟩ := reverseCard base fork stem m turn
  have live := ((q.ports i).mp ⟨can,eq⟩).resolve_right inside
  refine ⟨n.tag i,q.normal i live,?_⟩
  rw [show s.desk.s.g.h i+s.desk.s.g.h (recipient s k) =
    s.desk.s.g.h i- -s.desk.s.g.h (recipient s k) by grind only]
  exact q.price i live

theorem bearings (base : Turnstile sc u s w) (corr : Corresponds u s.desk)
    (fork : Fork base.corner.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (map : SignedNameMap u s (w.folder s.desk f t b) (Desk.spare w.cs) f)
    (p : Embark sc s.desk.s r f map.name (recipient s)
      (Ground u (w.folder s.desk f t b) (Desk.spare w.cs)) c) :
    let v := w.folder s.desk f t b
    let k := Desk.spare w.cs
    let Z : Disc := ⟨c,map.parity⟩
    Bearings sc u (s.desk.clip f t b).shelf.B v k Z ∧
      ∀D∈f.keys s.desk.s.g.block,Charge u v k Z sc (map.name D) (recipient s D) := by
  let v := w.folder s.desk f t b
  let k := Desk.spare w.cs
  let Z : Disc := ⟨c,map.parity⟩
  have raw : (s.desk.clip f t b).shelf.B=s.desk.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag f t b)).1
  have paid (D : Nat) (m : D∈f.keys s.desk.s.g.block) :
      Charge u v k Z sc (map.name D) (recipient s D) := by
    unfold Charge
    rw [(feeAt base fork fr stem m).1,(initialTip base fork fr stem).1,←corr.labels]
    exact p.pay D m
  refine ⟨⟨?_,?_,?_,?_⟩,paid⟩
  · rw [raw,←corr.labels,←corr.sign]
    exact p.chart
  · rw [(initialTip base fork fr stem).1,←corr.labels]
    exact p.total
  · intro j m
    obtain ⟨D,a,n,g,b⟩ := map.marked _ m
    have eq : bud v j=recipient s D := by simp [recipient,g,v]
    rw [←n,eq]
    exact ⟨p.used _ a,fun i=>(p.slot D a i).trans (b i),paid _ a⟩
  · intro j m
    obtain ⟨D,a,n,e,g,b⟩ := map.plain _ m
    rw [←n]
    have eq : point j (!Z.parity j)=recipient s D := by
      rw [recipient,e]
      exact g.symm
    rw [eq]
    exact ⟨p.used _ a,fun i=>(p.slot D a i).trans (b i),paid _ a⟩

/-- A fold at a normal (non-source) root constructs a physical signature
for every exposed port, including any number of reversed old units. -/
theorem positionedBorn (base : Turnstile sc u s w) (even : u.m%2=0) (dock : Docket (w.folder s.desk f t b))
    (corr : Corresponds u s.desk) (tie : s.desk.s.g.h x+s.desk.s.g.h y=0)
    (fork : Fork base.corner.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    ∃Z,Positioned sc u (s.desk.clip f t b).shelf (w.folder s.desk f t b) (Desk.spare w.cs) Z := by
  let v := w.folder s.desk f t b
  let k := Desk.spare w.cs
  let map := Names.latchBuild base even fork fr stem base.stock.cab corr
  have live := base.corner
  have account : Account s.desk.s (f.keys s.desk.s.g.block) (Ground u v k)
      map.name map.invert := ⟨map.back,scope base even corr fr stem⟩
  have bound : small s.desk.s.sign := by rw [corr.sign];exact smallCoeff _
  obtain ⟨z,p⟩ := embark live.book rfl rfl fork stem tie bound account
    (recipient s) (fun _ m=>oriented base fork stem m)
  let Z : Disc := ⟨z,map.parity⟩
  obtain ⟨funded,paid⟩ := bearings base corr fork fr stem map p
  have raw : (s.desk.clip f t b).shelf.B=s.desk.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag f t b)).1
  have top := (initialTip base fork fr stem).2
  have mk : k∈v.cs := bornLabel stem
  refine ⟨Z,funded,?_⟩
  intro i inn ex
  have keep := exposedAt base fork fr stem inn ex
  have m := keep.2.1
  have use := p.used _ m
  have fee := paid _ m
  have level := feeAt base fork fr stem m
  by_cases e : i=recipient s (s.desk.s.g.block i)
  · have ne : i≠s.desk.s.mouth f :=
      keep.2.2.resolve_left (by rw [stem];simp)
    have safe : z.Simple (Ground u v k) (coeff (s.desk.clip f t b).shelf.B)
        (map.name (s.desk.s.g.block i)) := by
      rw [raw,←corr.sign]
      exact p.free _ m (fun h=>ne (e.trans h))
    obtain ⟨g,q,tag⟩ := funded.back dock mk use fee (level.2.trans top.symm)
    rw [←e] at tag
    exact ⟨_,_,_,q,fun _=>safe,tag⟩
  obtain ⟨g,ok,price⟩ := positive base fork stem m keep.1 rfl e
  have axis := base.corner.bound _ keep.1
  have cost : H v i=s.desk.s.g.h i :=
    (Stack.oldHeight w fr axis).trans (base.escrow.ledger.prices _ keep.1).symm
  have reg := funded.inward (x:=i) (f:=g) dock mk use fee (by
    rw [raw,←corr.labels,←corr.sign]
    exact p.adapt _ m _ ok) (by
    rw [cost,top,level.1,AddCommMonoid.add_zero,←corr.labels]
    exact price)
  obtain ⟨f,q,tag⟩ := reg
  exact ⟨_,_,_,q,by simp,tag⟩

open Stack (extend)
variable {routes : Nat→List Nat} {cut : Cutout} {a : Desk F P}
theorem ourLabel (v : a.Unsealed sc) (i : Nat) : i∈Stack.birth a cut ↔ a.s.keep cut i := by
  rw [Stack.birth,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨v.bound _ h.1,h⟩⟩

theorem signedStored (base : Turnstile sc u s w) (even : u.m%2=0) (dock : Docket (w.folder s.desk cut t b))
    (corr : Corresponds u s.desk) (tie : s.desk.s.g.h x+s.desk.s.g.h y=0)
    (fork : Fork base.corner.family x y cut)
    (fr : s.desk.shelf.Fresh (s.desk.tag cut t b)) (stem : s.desk.s.before cut=some r) :
    Settled sc u (s.desk.clip cut t b).shelf (w.folder s.desk cut t b)
      (extend s.desk w cut routes) (Desk.spare w.cs) := by
  let a := s.desk
  let k := Desk.spare w.cs
  let out := w.folder a cut t b
  have v := base.corner
  have raw : (a.clip cut t b).shelf.B=a.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag cut t b)).1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i m
    rw [extend,ite_eq_left rfl,ourLabel v] at m
    rw [(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
    exact .inr ⟨v.bound i m.1,m.2.1⟩
  · obtain ⟨sender,member,parent⟩ := fork.root
    have pr : s.desk.s.prev (s.desk.s.g.block cut.neck)=some r := parent.trans stem
    have off := (v.book.parent _ _ sender pr).2.2.1
    refine ⟨cut.neck,?_⟩
    rw [extend,ite_eq_left rfl,ourLabel v]
    refine ⟨v.book.candidate sender,member,.inr ?_⟩
    intro eq
    exact off ((congrArg s.desk.s.g.role eq).symm.trans sender)
  · obtain ⟨A,n,p⟩ := v.book.pack (b:=v.family) rfl fork tie
    have step : ∀j∈a.s.ls,A j→place out k j := by
      intro j l m
      exact ((scope base even corr fr stem j).mpr ⟨l,(p.area j).mp m⟩).2
    have ne : a.s.before cut≠none := fun e=>by rw [show a.s.before cut=some r from stem] at e;contradiction
    obtain ⟨m,live,tag,normal⟩ := Stack.repoint n (p.normal ne) step
    rw [←corr.labels,raw,←corr.sign]
    refine ⟨m,?_,normal,?_⟩
    · intro i
      rw [live,p.names,extend,ite_eq_left rfl,ourLabel v]
    intro i mi
    rw [live] at mi
    have entered := (p.names _).mp mi
    have on := v.bound i entered.1
    have paid := initialTip base fork fr stem
    have anchor : start out k=a.s.input (a.s.before cut) := by
      rw [←dock.fromTip (bornLabel stem)]
      change out.p (tip out k)-depths out (tip out k)=_
      rw [paid.1,paid.2,show a.s.before cut=some r from stem,Book.input]
      grind only
    rw [tag,anchor,Stack.oldHeight w fr on]
    rw [show H w i=a.s.g.h i from (base.escrow.ledger.prices i entered.1).symm]
    exact p.price i mi
  intro i inn ex
  rw [extend,ite_eq_left rfl,ourLabel v]
  exact exposedAt base fork fr stem inn ex

theorem signedLabels (corr : Corresponds u s.desk) (base : Turnstile sc u s w)
    (even : u.m%2=0) (fresh : s.desk.shelf.Fresh (s.desk.tag cut t b)) :
    Corresponds u (s.desk.clip cut t b) := by
  let a := s.desk
  have scb : (a.clip cut t b).shelf.B=a.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag cut t b)).1
  refine ⟨corr.labels,?_ ,?_⟩
  · rw [scb]
    exact corr.sign
  intro l m
  have p := PortLaunch.fullPair (u:=u) even (List.mem_range.mp m)
  have inA : 2*l∈a.shelf.axes := Desk.realAxis
    (base.table.part.subset (bothEnds p).1)
  change (a.s.fold cut t b).owner l=(a.s.fold cut t b).g.block (2*l)
  rw [(Book.oldAxis fresh inA).2]
  change (if a.s.activeKey cut (a.s.owner l) then a.s.tipKey cut else a.s.owner l)=_
  rw [corr.owner l m]
  rfl


#print axioms scope
#print axioms initialTip
#print axioms prior
#print axioms exposedAt
#print axioms reverseCard
#print axioms oriented
#print axioms unmasked
#print axioms feeAt
#print axioms positive
#print axioms bearings
#print axioms positionedBorn
#print axioms ourLabel
#print axioms signedStored
#print axioms signedLabels
end PortChart.Exit.Reopen.Gauge.Latch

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
theorem Folios.afterForced (p : Folios sc u s w routes) (base : Turnstile sc u s w)
    (even : u.m%2=0) (tie : s.desk.s.g.h x+s.desk.s.g.h y=0)
    (fork : Fork base.corner.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (dock : Docket (w.folder s.desk c t b)) :
    ∀k∈(w.folder s.desk c t b).cs,
    (∃Z,Positioned sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b) k Z) ∧
      Settled sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b)
        (extend s.desk w c routes) k := by
  intro k m
  by_cases mk : k∈w.cs
  · exact p.inheritKey mk (PositionFrame.clip even base.escrow.toNetwork
      base.corner.book rfl fork fr mk) (Stack.retained mk)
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
    exact ⟨Latch.positionedBorn base even dock p.correspon tie fork fr stem,
      Latch.signedStored base even dock p.correspon tie fork fr stem⟩


/-- Actual immediate post-release fold. Its collision need not be the
one a fresh `meet` would select, and its parent need not satisfy the
forbidden rectangle condition required by `LiveState`. -/
theorem Folios.forced (p : Folios sc u s w routes) (base : Turnstile sc u s w)
    (even : u.m%2=0) (tie : s.desk.s.g.h x+s.desk.s.g.h y=0)
    (fork : Fork base.corner.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (dock : Docket (w.folder s.desk c t b)) :
    Folios sc u (latch s c t b) (w.folder s.desk c t b) (extend s.desk w c routes) := by
  have a := p.afterForced base even tie fork fr dock
  exact ⟨Latch.signedLabels p.correspon base even fr,
    fun k m=>(a k m).1,fun k m=>(a k m).2⟩

#print axioms Folios.afterForced
#print axioms Folios.forced
end PortChart.Exit.Reopen.Gauge.Mixed
