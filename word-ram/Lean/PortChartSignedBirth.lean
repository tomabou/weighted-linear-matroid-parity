import PortChartBornCost
import PortChartEmbark
import PortChartGaugeSignedNames

namespace PortChart.Exit.Reopen.Gauge.Mixed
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
theorem scope (base : Station sc u s w) (even : u.m%2=0) (corr : Corresponds u s.desk)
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
    have axis : 2*l∈s.desk.shelf.axes := Desk.realAxis (base.armed.ready.table.part.subset on)
    rw [corr.owner l m]
    exact ⟨m,(inside.resolve_left (Shelf.freed fr axis).1).2⟩
  rintro ⟨m,inK⟩
  have on := groundLine even m
  rw [corr.owner l m] at inK
  exact ⟨on,.inr ⟨Desk.realAxis (base.armed.ready.table.part.subset on),inK⟩⟩


theorem freshDocket (base : Station sc u s w) (cab : Cabinet s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) : Docket (w.folder s.desk f t b) := by
  have e := base.escrow
  have v := base.armed.ready.live
  have fresh := e.folder fr base.armed.ready.table v rfl rfl fork
  exact ⟨cab.top.respond e.loc fr .fuse,fresh.unique,fresh.own,fresh.due⟩

theorem initialTip (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    let v := w.folder s.desk f t b
    let top := tip v (Desk.spare w.cs)
    v.p top=s.desk.s.g.h r ∧ depths v top=0 := by
  let v := w.folder s.desk f t b
  let top := tip v (Desk.spare w.cs)
  have live := base.armed.ready.live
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

theorem prior (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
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
theorem exposedAt (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (fresh : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (inn : (w.folder s.desk f t b).sets (Desk.spare w.cs) i=true)
    (ex : exposed (s.desk.clip f t b).shelf (w.folder s.desk f t b) (Desk.spare w.cs) i) :
    s.desk.s.keep f i := by
  let a := s.desk
  let d := a.tag f t b
  let live := base.armed.ready.live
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


theorem reverseCard (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (turn : recipient s k≠s.desk.s.gate k) :
    ∃n,s.desk.s.Backward sc k (recipient s k) n := by
  obtain ⟨j,p,sj,rfl,pr⟩ := prior base fork stem m
  have fact := base.armed.ready.active j p sj pr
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

theorem oriented (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (turn : recipient s k≠s.desk.s.gate k) :
    Solo s.desk.s k (recipient s k) := by
  obtain ⟨_,q⟩ := reverseCard base fork stem m turn
  exact q.names

theorem unmasked (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block) :
    (∀l∈w.cs,w.sets l (recipient s k)=false) ∧ s.desk.s.candidate (recipient s k)=true := by
  have live := base.armed.ready.live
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

theorem feeAt (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (m : i∈f.keys s.desk.s.g.block) :
    let v := w.folder s.desk f t b
    let g := recipient s i
    v.p g=s.desk.s.g.h g ∧ depths v g=0 := by
  let g := recipient s i
  let v := w.folder s.desk f t b
  have a := unmasked base fork stem m
  have axis := base.armed.ready.live.bound _ a.2
  have e : depths v g=0 := by
    rw [folderDepth]
    exact depthOff w.q w.sets w.cs a.1
  have cost : H v g=s.desk.s.g.h g :=
    (Stack.oldHeight w fr axis).trans (base.escrow.ledger.prices _ a.2).symm
  change v.p g-depths v g=_ at cost
  rw [e] at cost
  exact ⟨by change v.p g=_;grind only,e⟩

theorem positive (base : Station sc u s w)
    (fork : Fork base.armed.ready.live.family x y f)
    (stem : s.desk.s.before f=some r) (m : k∈f.keys s.desk.s.g.block)
    (can : s.desk.s.candidate i=true) (eq : s.desk.s.g.block i=k)
    (inside : i≠recipient s k) :
    ∃g,Good s.desk.s.ls s.desk.s.sign (s.desk.s.Own k) g ∧
      Enc sc (s.desk.s.g.h i+s.desk.s.g.h (recipient s k)) (code g s.desk.s.ls) := by
  by_cases turn : recipient s k=s.desk.s.gate k
  · obtain ⟨j,p,sj,rfl,pr⟩ := prior base fork stem m
    have live := base.armed.ready.live
    have on := live.bound i can
    have si : s.desk.s.g.role i=.plus := by
      cases flag : s.mark (s.desk.s.g.block j) with
      | none =>
        have ne : i≠s.desk.s.entry j := fun e=>inside (e.trans turn.symm)
        have e := ((base.two sj pr flag i on).mp eq).resolve_left ne
        exact e ▸ sj
      | some d =>
        have e : recipient s (s.desk.s.g.block j)=d := by simp [recipient,flag]
        have v := base.ports.sweep _ _ flag i on eq (fun q=>inside (q.trans e.symm)) (.inl can)
        have ng := (live.book.parent _ _ sj pr).2.2.1
        have ni := live.notIdle (live.book.entrance sj pr).1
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

#print axioms scope
#print axioms freshDocket
#print axioms initialTip
#print axioms prior
#print axioms exposedAt
#print axioms reverseCard
#print axioms oriented
#print axioms unmasked
#print axioms feeAt
#print axioms positive
end PortChart.Exit.Reopen.Gauge.Mixed
