import WordGaugeProbe
import WordSenderFocus
/-! Exact mixed-price projection over the original auxiliary radix.
No-carry is applied *before* reordering coordinates for equality.
The inside equation does not mention the sender; the exteriorEq lookup
does not mention the interior idle address. -/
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

open WordOrbit.Address (axes)
open ParityBud ParityRoute
open WordRelative.Source WordRelative
variable {n l : Nat} {f g o v p : Nat→Int} {V : Lex P} {ls : List Nat} {T : TensorBlocks.Table}

theorem codeZero (lim : ∀l∈ls, -31≤f l ∧ f l≤31) :
    code f ls=0 ↔ ∀l∈ls,f l=0 := by
  induction ls with
  | nil => simp [ParityRoute.code]
  | cons i ls ih =>
    have bound:=lim i List.mem_cons_self
    rw [ParityRoute.code,List.forall_mem_cons,←ih (fun j mj=>lim j (List.mem_cons_of_mem _ mj))]
    omega

theorem exactAux (tag : Tagged sc ls V f) (lim : ∀l∈ls,-31≤f l ∧ f l≤31) :
    V.aux=0 ↔ ∀l∈ls,f l=0 := by
  rw [←codeZero lim]
  change (V.aux+V.aux)+(V.aux+V.aux)=code f ls • sc.unitW at tag
  constructor
  · intro e
    apply ParityPriceDigits.inject sc
    rw [←tag,IntModule.zero_zsmul,e]
    grind only
  intro z
  rw [z,IntModule.zero_zsmul] at tag
  grind

theorem recoverIdle {A C : Lex P} (rt : Tagged sc ls (A+C) f)
    (body : Tagged sc ls A v) (bud : Tagged sc ls C p)
    (rl : ∀l∈ls,-4≤f l ∧ f l≤4) (bl : ∀l,-12≤v l ∧ v l≤12)
    (pl : ∀l,-12≤p l ∧ p l≤12) (m : l∈ls) : v l=f l-p l := by
  have h:=joined rt (negative (joined body bud))
  rw [show (A+C)+(A+C)+-((A+A)+(C+C))=0+0 by
    change _=(0:Lex P)+0;grind only] at h
  have back := (exactAux (V:=(0:Lex P)) h (by
    intro i mi
    have:=rl i mi;have:=bl i;have:=pl i
    omega)).mp rfl l m
  omega

noncomputable def offsetAt (a : Ready sc u x) (r : x.line.desk.s.Sender) (l : Nat) :=
  let t := (Signed.cat a.state.toRoundInvariant).tree.digit r l
  t+t

def inside (w : Books P) (k n : Nat) (o p f : Nat→Int) :=
  ∀l<n,w.sets k (2*l)=true → o l-p l+f l=0

def exteriorEq (w : Books P) (k n : Nat) (o p s : Nat→Int) :=
  ∀l<n,w.sets k (2*l)=false → o l+s l-p l=0

theorem equations (a : Ready sc u x) (r : x.line.desk.s.Sender)
    (h : Stable z.book x) (a₀ : Ready sc u z)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d)
    (mk : k∈z.book.cs) (eq : z.book.stalk k=d)
    (origin : Tagged sc (List.range (grand u)) x.line.desk.s.origin o)
    (ob : ∀l,-14≤o l+Signed.mid x.line.desk.shelf.B l ∧
      o l+Signed.mid x.line.desk.shelf.B l≤14)
    (body : Tagged sc (List.range (grand u)) (x.line.desk.s.g.h i) v)
    (bl : ∀l,-12≤v l ∧ v l≤12)
    (bud : Tagged sc (List.range (grand u)) (x.book.p d) p)
    (pl : ∀l,-12≤p l ∧ p l≤12)
    (rt : Tagged sc (List.range (grand u)) (x.line.desk.s.g.h i+x.book.p d) f)
    (rl : ∀l<grand u,f l≠0 → z.book.sets k (2*l)=true ∧
      f l=2*ForestLine.coeff x.line.desk.shelf.B l) :
    (x.line.desk.s.g.h r.val+x.line.desk.s.g.h i).aux=0 ↔
      inside z.book k (grand u) o p f ∧ exteriorEq z.book k (grand u) o p (offsetAt a r) := by
  have inv:=a.state.toRoundInvariant
  obtain ⟨j,mj,ed,scope⟩:=fixedMask a h.1 mi idle own
  have same:=stalkUnique a₀ mk mj (eq.trans ed.symm)
  subst j
  have labels:=a.state.folios.correspon.labels
  have mix:=Signed.mixed inv r i o v (by rwa [labels]) (by rwa [labels])
    (fun l=>by have:=ob l;omega) (fun l=>by have:=bl l;omega)
  dsimp only at mix
  rw [labels] at mix
  rw [exactAux mix.1 (fun l _=>mix.2.1 l)]
  have read (l : Nat) (m : l<grand u) : v l=f l-p l := by
    apply recoverIdle rt body bud _ bl pl (List.mem_range.mpr m)
    intro j mj
    by_cases e : f j=0
    · omega
    rw [(rl j (List.mem_range.mp mj) e).2,ForestLine.coeff,ParityGrowth.sign]
    split <;> decide
  have vanish (l : Nat) (m : l<grand u) (yes : z.book.sets k (2*l)=true) :
      offsetAt a r l=0 := by
    unfold offsetAt
    rw [Signed.disjoint inv mi idle r l ((scope l m).mpr yes)]
    rfl
  have absent (l : Nat) (m : l<grand u) (no : z.book.sets k (2*l)=false) : f l=0 :=
    Classical.byContradiction fun ne=>Bool.false_ne_true (no.symm.trans (rl l m ne).1)
  change (∀l∈List.range (grand u),o l+offsetAt a r l+v l=0) ↔ _
  constructor
  · intro hit
    constructor
    · intro l m yes
      have:=hit l (List.mem_range.mpr m)
      rw [vanish l m yes,read l m] at this
      omega
    intro l m no
    have:=hit l (List.mem_range.mpr m)
    rw [read l m,absent l m no] at this
    omega
  rintro ⟨hit,out⟩ l ml
  have m:=List.mem_range.mp ml
  rw [read l m]
  cases e : z.book.sets k (2*l) with
  | false=>rw [absent l m e];have:=out l m e;omega
  | true=>rw [vanish l m e];have:=hit l m e;omega


theorem uniqueOuter (a : Ready sc u x) (h : Stable z.book x) (a₀ : Ready sc u z)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d)
    (mk : k∈z.book.cs) (eq : z.book.stalk k=d)
    {r s : x.line.desk.s.Sender}
    (fr : exteriorEq z.book k (grand u) o p (offsetAt a r))
    (fs : exteriorEq z.book k (grand u) o p (offsetAt a s)) : r=s := by
  have inv:=a.state.toRoundInvariant
  obtain ⟨j,mj,ed,scope⟩:=fixedMask a h.1 mi idle own
  have same:=stalkUnique a₀ mk mj (eq.trans ed.symm)
  subst j
  let v:=Signed.cat inv
  apply ForestSidon.injective v.tree.model
  intro l
  change v.tree.digit r l=v.tree.digit s l
  by_cases m : l<grand u
  · cases z₁ : z.book.sets k (2*l) with
    | true =>
      have own:=(scope _ m).mpr z₁
      exact (Signed.disjoint inv mi idle r l own).trans (Signed.disjoint inv mi idle s l own).symm
    | false =>
      have er:=fr l m z₁
      have es:=fs l m z₁
      change o l+(v.tree.digit r l+v.tree.digit r l)-p l=0 at er
      change o l+(v.tree.digit s l+v.tree.digit s l)-p l=0 at es
      omega
  have no : l∉x.line.desk.s.ls := by rw [a.state.folios.correspon.labels,List.mem_range];exact m
  exact (v.tree.supported r l no).trans (v.tree.supported s l no).symm

variable {buf : Nat→Nat→Int}
theorem reachedSplit (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (re : Reach T sc u x) (a₀ : Ready sc u z) (h : Stable z.book x)
    (bank : LowBank sc (grand u) z.book buf)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d) (ne : i≠d) :
    ∃k∈z.book.cs,z.book.stalk k=d ∧ z.book.sets k i=true ∧
      x.line.desk.s.g.h i=translated z.book x k i ∧
    ∃o p,Tagged sc (List.range (grand u)) x.line.desk.s.origin o ∧
      Tagged sc (List.range (grand u)) (x.book.p d) p ∧
      (∀r : x.line.desk.s.Sender,
        x.line.desk.s.g.h r.val+x.line.desk.s.g.h i=0 ↔
          inside z.book k (grand u) o p (probe z.book buf k i) ∧
          exteriorEq z.book k (grand u) o p (offsetAt re.authorized.1 r) ∧
          (x.line.desk.s.g.h r.val+x.line.desk.s.g.h i).main=0) ∧
      ∀r s,exteriorEq z.book k (grand u) o p (offsetAt re.authorized.1 r) →
        exteriorEq z.book k (grand u) o p (offsetAt re.authorized.1 s) → r=s := by
  have a:=re.authorized.1
  obtain ⟨k,mk,eq,group⟩:=atMark a h mi idle own
  obtain ⟨on,fee⟩:=group i mi rfl ne idle
  obtain ⟨o,origin,ob⟩:=Signed.focus big even legal re
  obtain ⟨v,body,bl⟩:=Signed.exposed big even legal re mi idle
  obtain ⟨dm,di,_,pay⟩:=share a mi idle own
  obtain ⟨p,bud,pl⟩:=Signed.exposed big even legal re dm di
  rw [pay] at bud
  obtain ⟨f,rt,rs⟩:=Signed.route a.state.toRoundInvariant mi idle own ne
  have dk:=Slice.docket a₀.state.mounted.st a₀.state.mounted.stock.cab
  have same:=bank.read dk mk on (show Tagged sc (List.range (grand u)) (relPrice z.book k i) f
      by rwa [←fee]) (by
    intro j _
    by_cases e : f j=0
    · omega
    rw [(rs j e).2.2,ForestLine.coeff,ParityGrowth.sign]
    split <;> decide)
  obtain ⟨j,mj,ed,scope⟩:=fixedMask a h.1 mi idle own
  have ident:=stalkUnique a₀ mk mj (eq.trans ed.symm)
  subst j
  refine ⟨k,mk,eq,on,?_,o,p,origin,bud,?_,fun _ _=>uniqueOuter a h a₀ mi idle own mk eq⟩
  · unfold translated
    rw [eq]
    unfold relPrice at fee
    grind only
  intro r
  have split:=equations a r h a₀ mi idle own mk eq origin ob body bl bud pl rt
    (fun l ml e=>⟨(scope l ml).mp (rs l e).2.1,(rs l e).2.2⟩)
  have iff : inside z.book k (grand u) o p (probe z.book buf k i) ↔
      inside z.book k (grand u) o p f :=
    ⟨fun v l m yes=>by rw [←same l m];exact v l m yes,
     fun v l m yes=>by rw [same l m];exact v l m yes⟩
  rw [iff]
  constructor
  · intro hit
    obtain ⟨u,v⟩:=split.mp (by rw [hit];rfl)
    exact ⟨u,v,by rw [hit];rfl⟩
  rintro ⟨u,v,m⟩
  exact ParityPrice.ext m (split.mpr ⟨u,v⟩)

#print axioms uniqueOuter
#print axioms reachedSplit
#print axioms equations
end WordOrbit.Raw
