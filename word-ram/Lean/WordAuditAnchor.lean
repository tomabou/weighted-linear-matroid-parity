import WordGaugeProbe
import WordAuditDigits
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)

open WordGram (Terms combination)
variable {m k j i r b v:Nat}


namespace Anchor
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Raw (relPrice Stable LowBank probe)
open ParityConnectGate (Below)
open PortChart.Exit.Doorway (Sites)
variable {w:Books P} {s:Frontline F P} {n:Nat} {f:Nat→Int} {buf:Nat→Nat→Int}

/-- The only axes for which an opening may ever request an old low-word
center are child route members and tips. Their relative digits are smaller
than the generic gauge bound and are stable through every parent release. -/
def Tight (sc:Scalars P) (u:Input F P) (w:Books P) (k i:Nat) :=
  ∃f:Nat→Int,ParityRoute.small f ∧ (∀d,¬Ground u w k d→f d=0) ∧
    Enc sc (relPrice w k i) (grade (grand u) f)

theorem atChild (a:Ready sc u x) (mj:j∈x.book.cs)
    (hit:i=x.book.tip j ∨ i∈x.routes j) : Tight sc u x.book j i := by
  have dk:=Slice.docket a.state.mounted.st a.state.mounted.stock.cab
  rcases hit with rfl|mem
  · refine ⟨fun _=>0,fun _=>(by decide : (-2:Int)≤0 ∧ (0:Int)≤2),fun _ _=>rfl,?_⟩
    rw [grade,tag_zero]
    unfold relPrice Enc
    rw [IntModule.zero_zsmul]
    change ((H x.book (tip x.book j)).aux-(H x.book (tip x.book j)).aux)+
      ((H x.book (tip x.book j)).aux-(H x.book (tip x.book j)).aux)=(0:P);grind
  obtain ⟨node,live,_,price⟩:=(a.state.folios.stored _ mj).1.node
  have use:=(live i).mpr mem
  have h:=node.good i use
  refine ⟨node.tag i,h.small,?_,?_⟩
  · intro d off
    apply Classical.byContradiction
    intro nz
    have e:=h.used d nz
    have lt:=List.mem_range.mp e.2.1
    exact off ⟨_root_.of_decide_eq_true ((PortEpoch.Physical.Sparse.raw_iff a.state.even _).mpr
      (by omega)),e.1⟩
  rw [relPrice,dk.fromTip mj]
  exact price i use

theorem lift (a:Ready sc u x) (mk:k∈x.book.cs) (child:Child x.book j k)
    (val:Tight sc u x.book j i) : Tight sc u x.book k i := by
  have dk:=Slice.docket a.state.mounted.st a.state.mounted.stock.cab
  obtain ⟨z,bear⟩:=a.state.folios.indexed _ mk
  obtain ⟨f,hp,sil,fee⟩:=val
  obtain ⟨use,loc,charge⟩:=bear.fact.marked j child
  let p:=bear.fact.chart.rule
  let side:=z.wheel.side (2*j+1) true
  refine ⟨fun l=>side l+f l,?_,?_,?_⟩
  · intro l
    change -2≤side l+f l ∧ side l+f l≤2
    by_cases e:Ground u x.book j l
    · have hz:side l=0:=p.blanks _ use true l ((loc l).mpr e)
      rw [hz,Int.zero_add]
      exact hp l
    rw [sil _ e,Int.add_zero]
    by_cases h:side l=0
    · rw [h];decide
    unfold side
    rw [(p.digits _ use true l h).2.2]
    exact smallCoeff _ l
  · intro l off
    change side l+f l=0
    have no:¬Ground u x.book j l:=fun s=>off ⟨s.1,child.below _ s.2⟩
    have hz:side l=0:=Classical.byContradiction (fun h=>off (p.digits _ use true l h).1)
    rw [hz,sil _ no,Int.zero_add]
  have eq:relPrice x.book k i=
      -x.book.p (bud x.book j)-x.book.p (tip x.book k)+relPrice x.book j i := by
    rw [relPrice,relPrice,dk.fromTip mk,dk.fromTip child.key]
    have e:=dk.fromTip mk
    have f:Gauge.start x.book j= -(x.book.p (bud x.book j)-ancestorPay x.book j) -
        (ancestorPay x.book j+ancestorPay x.book j):=rfl
    have d:=dk.childDepth mk child
    change x.book.p (tip x.book k)-Spine.depths x.book (tip x.book k)=_ at e
    grind only
  rw [eq]
  exact WordRelative.joined charge fee

theorem ascend (a:Ready sc u x) (mk:k∈x.book.cs)
    (val:Tight sc u x.book k i) (mj:j∈x.book.cs) (above:Below x.book.sets k j) :
    Tight sc u x.book j i := by
  have top:=a.state.mounted.stock.cab.top
  have aux (ls:List Nat)
      (ord:ls.Pairwise fun p q=>¬Below x.book.sets p q)
      (sub:ls⊆x.book.cs)
      (cl:∀p∈ls,∀q,Child x.book q p→q∈ls) :
      ∀p∈ls,Below x.book.sets k p→Tight sc u x.book p i := by
    induction ls with
    | nil=>intro i m;contradiction
    | cons p ls ih=>
      obtain ⟨left,ord⟩:=List.pairwise_cons.mp ord
      have cl':∀q∈ls,∀j,Child x.book j q→j∈ls:=by
        intro q h j c
        exact (List.mem_cons.mp (cl q (List.mem_cons_of_mem _ h) j c)).resolve_left
          (fun e=>left q h (e ▸ c.below))
      have prev:=ih ord (fun _ h=>sub (List.mem_cons_of_mem _ h)) cl'
      intro q h eq
      rcases List.mem_cons.mp h with rfl|m
      · by_cases e:k=q
        · exact e ▸ val
        obtain ⟨d,c,le⟩:=Child.enclosing top mk e eq
        have m:=(List.mem_cons.mp (cl q List.mem_cons_self d c)).resolve_left c.ne
        exact lift a (sub List.mem_cons_self) c (prev d m le)
      exact prev q m eq
  exact aux x.book.cs (List.pairwise_reverse.mp top.order) (fun _ m=>m)
    (fun _ _ _ h=>h.key) j mj above


theorem inheritAt (stable:Stable z.book x) (mk:k∈x.book.cs)
    (valid:¬Sealed x.line x.book k) (on:x.book.sets k i=true)
    (val:Tight sc u x.book k i) : Tight sc u z.book k i := by
  obtain ⟨_,mask,_⟩:=stable.1 _ mk valid
  obtain ⟨f,hp,sil,enc⟩:=val
  rw [stable.2 _ mk valid _ on] at enc
  refine ⟨f,hp,fun d off=>sil d ?_,enc⟩
  unfold Ground
  rw [mask]
  exact off

def raw (w:Books P) (buf:Nat→Nat→Int) (i d:Nat) :=
  probe w buf (Gauge.Word.root w i) i d / 2

def centerRow (w:Books P) (buf:Nat→Nat→Int) (n i d:Nat) :=
  if d<n ∧ w.cs.any (fun k=>w.sets k i)=true then max (-2) (min 2 (raw w buf i d)) else 0

theorem limited (w:Books P) (buf:Nat→Nat→Int) (n i:Nat) : ParityRoute.small (centerRow w buf n i) := by
  intro d
  unfold centerRow
  split <;> omega

theorem zero (n i d:Nat)
    (outside:d≥n ∨ ¬∃k∈w.cs,w.sets k i=true) : centerRow w buf n i d=0 := by
  unfold centerRow
  rw [ite_eq_right]
  intro h
  exact outside.elim (fun l=>Nat.not_lt_of_ge l h.1) (fun bad=>bad (List.any_eq_true.mp h.2))

theorem extract_center (bank:LowBank sc (grand u) z.book buf) (orig:Ready sc u z)
    (mk:k∈z.book.cs) (on:z.book.sets k i=true)
    (root:Gauge.Word.root z.book i=k) (val:Tight sc u z.book k i) :
    Enc sc (relPrice z.book k i) (grade (grand u) (centerRow z.book buf (grand u) i)) ∧
    ∀d<grand u,raw z.book buf i d=centerRow z.book buf (grand u) i d ∧
      probe z.book buf k i d=2*centerRow z.book buf (grand u) i d := by
  have dk:=Slice.docket orig.state.mounted.st orig.state.mounted.stock.cab
  obtain ⟨f,hf,_,enc⟩:=val
  have get:=bank.read dk mk on (WordRelative.joined enc enc) (by intro d _;dsimp only;have:=hf d;omega)
  have eq (d:Nat) (lt:d<grand u) :
      centerRow z.book buf (grand u) i d=f d ∧ raw z.book buf i d=f d:=by
    have live:z.book.cs.any (fun k=>z.book.sets k i)=true:=List.any_eq_true.mpr ⟨k,mk,on⟩
    have p:=get d lt
    have :=hf d
    rw [centerRow,ite_eq_left ⟨lt,live⟩,raw,root]
    omega
  constructor
  · rw [grade,show ParityRoute.code (centerRow z.book buf (grand u) i) (List.range (grand u))=
        ParityRoute.code f (List.range (grand u)) from
        ParityNest.code_eq (fun d h=>(eq d (List.mem_range.mp h)).1)]
    exact enc
  intro d lt
  rw [(eq d lt).1,(eq d lt).2,get _ lt]
  exact ⟨rfl,(Int.two_mul _).symm⟩

def Covers (sc:Scalars P) (u:Input F P) (z:Sheet F P) (buf:Nat→Nat→Int) (h i:Nat) :=
  h∈z.book.cs ∧ z.book.sets h i=true ∧ Gauge.Word.root z.book i=h ∧
  Enc sc (relPrice z.book h i) (grade (grand u) (centerRow z.book buf (grand u) i)) ∧
  ∀d<grand u,raw z.book buf i d=centerRow z.book buf (grand u) i d ∧
    probe z.book buf h i d=2*centerRow z.book buf (grand u) i d

theorem coverage (bank:LowBank sc (grand u) z.book buf) (orig:Ready sc u z)
    (stable:Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k) (child:Child x.book j k) :
    ∃h,Covers sc u z buf h (x.book.tip j) ∧ ∀i∈chosen x j,Covers sc u z buf h i := by
  have mk:k∈x.book.cs:=sites.mem
  obtain ⟨mz,mask,_⟩:=stable.1 _ mk valid
  obtain ⟨h,mh,above,root⟩:=Gauge.Word.common orig.state.mounted.stock.cab.top mz
  have all (i:Nat) (on:x.book.sets j i=true) (hit:i=x.book.tip j ∨ i∈x.routes j) :
      Covers sc u z buf h i:=by
    have p:=child.below i on
    have q:z.book.sets k i=true:=by rw [←mask];exact p
    have r:=root i q
    have tight:Tight sc u x.book k i:=lift (x:=x.pre) pre mk child (atChild (x:=x.pre) pre child.key hit)
    have old:=inheritAt stable mk valid p tight
    have up:=ascend orig mz old mh above
    exact ⟨mh,above i q,r,extract_center bank orig mh (above i q) r up⟩
  have dk:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  refine ⟨h,all _ (dk.both child.key).1 (.inl rfl),?_⟩
  intro i mi
  have both:=(List.mem_filter.mp mi).2
  rw [Bool.and_eq_true] at both
  obtain ⟨on,v⟩:=both
  exact all _ on (_root_.of_decide_eq_true v)

#print axioms coverage

#print axioms ascend
end Anchor
end WordAudit
