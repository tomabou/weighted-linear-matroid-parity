import WordAuditAnchor
import WordGaugeSieve
import WordThreadLoop

/-! Two reusable physical rows for a marked idle body. The first
depends only on the phase-entry axis. The second depends only on the
marked stalk and its price, not on the member of the mask. Thus a
release which exposes many old bodies does not require a separate
Gram label for every (exposure,body) pair. -/
namespace WordOrbit.Raw.Affine
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open WordOrbit.Address (axes)
open ParityBud ParityRoute
open WordRelative.Source WordRelative
open WordAudit (grade)
open WordAudit.Anchor (Tight centerRow limited ascend extract_center atChild)
open WordRAM.Native (Enabled)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {i j k d t : Nat} {w : Books P}
  {n l : Nat} {f g o v p : Nat→Int} {V : Lex P} {ls : List Nat} {T : TensorBlocks.Table}
  {buf : Nat→Nat→Int}

theorem interior (a : Ready sc u x) (m : i∈axes x)
    (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d) (ne : i≠d)
    (fee : x.line.desk.s.g.h i+x.book.p d=relPrice w k i)
    (scope : ∀l<grand u,x.line.desk.s.owner l=x.line.desk.s.g.block i ↔ w.sets k (2*l)=true) :
    Tight sc u w k i := by
  have inv := a.state.toRoundInvariant
  obtain ⟨rest,site,tag⟩ := inv.mounted.st.armed.ready.rest i m idle
  rw [own] at tag
  obtain ⟨node,on,normal,cost⟩ := rest.node
  have li := (on i).mpr (site.resolve_left (fun e=>ne (e.trans tag.2.symm)))
  have h := cost i li
  rw [←tag.2,(Signed.leaf inv m idle own).2,congrArg (ParityRoute.code (node.tag i))
    inv.folios.correspon.labels,show x.line.desk.s.g.h i - -x.book.p d =
      x.line.desk.s.g.h i + x.book.p d by grind,fee] at h
  refine ⟨node.tag i,(normal i li).small,?_,h⟩
  intro l bad
  exact Classical.byContradiction fun e => by
    obtain ⟨cover,mem,_⟩ := (normal i li).used l e
    rw [inv.folios.correspon.labels,List.mem_range] at mem
    exact bad ⟨_root_.of_decide_eq_true ((PortEpoch.Physical.Sparse.raw_iff a.state.even _).mpr
      (by omega)),(scope l mem).mp cover⟩

def commonRow (z : Sheet F P) (buf : Nat→Nat→Int) (n i l : Nat) :=
  2 * centerRow z.book buf n i l

theorem small (z : Sheet F P) (buf : Nat→Nat→Int) (n i l : Nat) :
    -4≤commonRow z buf n i l ∧ commonRow z buf n i l≤4 := by
  have := limited z.book buf n i l
  unfold commonRow;omega

theorem anchored (a₀ : Ready sc u z) (bank : LowBank sc (grand u) z.book buf)
    (mk : k∈z.book.cs) (on : z.book.sets k i=true) (val : Tight sc u z.book k i) :
    Tagged sc (List.range (grand u)) (relPrice z.book k i)
      (fun l => commonRow z buf (grand u) i l - commonRow z buf (grand u) (tip z.book k) l) := by
  obtain ⟨h,mh,above,root⟩:=Gauge.Word.common a₀.state.mounted.stock.cab.top mk
  have dk := Slice.docket a₀.state.mounted.st a₀.state.mounted.stock.cab
  have tipOn := (dk.both mk).1
  have ci := (extract_center bank a₀ mh (above i on) (root i on)
    (ascend a₀ mk val mh above)).1
  have ct := (extract_center bank a₀ mh (above _ tipOn) (root _ tipOn)
    (ascend a₀ mk (atChild a₀ mk (Or.inl rfl)) mh above)).1
  unfold grade at ci ct
  have e := joined (joined ci ci) (negative (joined ct ct))
  rw [show relPrice z.book h i + relPrice z.book h i +
      -(relPrice z.book h (tip z.book k) + relPrice z.book h (tip z.book k)) =
      relPrice z.book k i + relPrice z.book k i by unfold relPrice;grind only] at e
  unfold commonRow
  simp only [Int.two_mul,Int.sub_eq_add_neg]
  exact e

def boss (x : Sheet F P) (i : Nat) :=
  (x.line.mark (x.line.desk.s.g.block i)).getD i

def key (x : Sheet F P) (i : Nat) :=
  (boss x i,x.book.p (boss x i))

def oldTip (z : Sheet F P) (d : Nat) :=
  tip z.book ((z.book.cs.find? (fun k => decide (z.book.stalk k=d))).getD 0)

theorem oldTip_exact (a₀ : Ready sc u z) (mk : k∈z.book.cs) (eq : z.book.stalk k=d) :
    oldTip z d = tip z.book k := by
  unfold oldTip
  cases e : z.book.cs.find? (fun j => decide (z.book.stalk j=d)) with
  | none => exact False.elim ((List.find?_eq_none.mp e) _ mk (decide_eq_true eq))
  | some j =>
    have eq' : z.book.stalk j=d := by simpa using (List.find?_some e)
    rw [stalkUnique a₀ (List.mem_of_find?_eq_some e) mk (eq'.trans eq.symm)]
    rfl

def charge (z : Sheet F P) (i : Nat) :=
  relPrice z.book (Gauge.Word.root z.book i) i

def firstPrice (z : Sheet F P) (i d : Nat) : Lex P := if i=d then 0 else -charge z i

def secondPrice (z : Sheet F P) (group : Bool) (key : Nat × Lex P) :=
  if group then charge z (oldTip z key.1)+key.2 else -key.2

def firstDigit (z : Sheet F P) (buf : Nat→Nat→Int) (n i d l : Nat) :=
  if i=d then 0 else -commonRow z buf n i l

def secondDigit (z : Sheet F P) (buf : Nat→Nat→Int) (n : Nat)
    (group : Bool) (d : Nat) (p : Nat→Int) (l : Nat) :=
  if group then commonRow z buf n (oldTip z d) l+p l else -p l

def active (x : Sheet F P) (i : Nat) := decide (i≠boss x i)

def value (z x : Sheet F P) (buf : Nat→Nat→Int) (n i : Nat) (p : Nat→Int) (l : Nat) :=
  -(firstDigit z buf n i (boss x i) l+secondDigit z buf n (active x i) (boss x i) p l)

theorem smallPair (z : Sheet F P) (buf : Nat→Nat→Int) (n i d : Nat) (group : Bool)
    (hp : ∀l,-12≤p l ∧ p l≤12) (l : Nat) :
    (firstDigit z buf n i d l).natAbs ≤ 4 ∧
    (secondDigit z buf n group d p l).natAbs ≤ 16 := by
  have := hp l
  have := small z buf n i l
  have := small z buf n (oldTip z d) l
  unfold firstDigit secondDigit;split <;> split <;> omega

theorem center (a : Ready sc u x) (m : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    key x i∈centers x ∧ boss x i∈axes x ∧ x.line.desk.s.g.role (boss x i)=.idle ∧
    x.line.desk.s.g.h (boss x i)=x.book.p (boss x i) := by
  unfold key boss
  cases own : x.line.mark (x.line.desk.s.g.block i) with
  | none =>
    have st:=a.state.mounted.st
    have bare := fun k mk => st.ports.unmarked st.escrow.toNetwork own (l:=k) mk
    exact ⟨frozen m (by simp [WordOrbit.raw,own,idle]),m,idle,
      (st.escrow.passive i m idle).trans (WordSize.uncovered bare)⟩
  | some d =>
    obtain ⟨q,r,p,e⟩ := share a m idle own
    exact ⟨p,q,r,e⟩

theorem unique (first : Tagged sc (List.range n) V f) (second : Tagged sc (List.range n) V g)
    (bnd : ∀l∈List.range n,-31≤f l-g l ∧ f l-g l≤31) :
    ∀l<n,f l=g l := by
  have h := joined first (negative second)
  rw [show V+V+-(V+V)=(0:Lex P)+0 by grind only] at h
  intro l lt
  have e := (exactAux (V:=(0:Lex P)) h (by
    intro j m;have := bnd j m;omega)).mp rfl l (List.mem_range.mpr lt)
  omega

theorem resolve (h : Enabled T sc u x) (a₀ : Ready sc u z)
    (stable : Stable z.book x) (bank : LowBank sc (grand u) z.book buf)
    (m : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    (i=boss x i ∨ i∈axes z ∧ oldTip z (boss x i)∈axes z) ∧
    firstPrice z i (boss x i) + secondPrice z (active x i) (key x i) = -x.line.desk.s.g.h i ∧
    ∀p, Tagged sc (List.range (grand u)) (x.book.p (boss x i)) p →
      (∀l,-12≤p l ∧ p l≤12) →
      Tagged sc (List.range (grand u)) (x.line.desk.s.g.h i) (value z x buf (grand u) i p) ∧
      ∀l,-12≤value z x buf (grand u) i p l ∧ value z x buf (grand u) i p l≤12 := by
  have a := h.reached.authorized.1
  obtain ⟨_,dm,di,pay⟩ := center a m idle
  by_cases direct : i=boss x i
  · rw [←direct] at pay
    refine ⟨.inl direct,?_,?_⟩
    · simp [firstPrice,secondPrice,key,active,←direct,pay];grind only
    intro p tag bound
    rw [←direct] at tag
    have e : value z x buf (grand u) i p=p := by
      funext l;simp [value,firstDigit,secondDigit,active,←direct]
    rw [e,pay]
    exact ⟨tag,bound⟩
  have own : x.line.mark (x.line.desk.s.g.block i)=some (boss x i) := by
    unfold boss at *
    cases eq : x.line.mark (x.line.desk.s.g.block i) with
    | none => simp [eq] at direct
    | some d => rfl
  obtain ⟨k,mk,eq,group⟩ := atMark a stable m idle own
  obtain ⟨on,fee⟩ := group i m rfl direct idle
  obtain ⟨j,mj,id,scope⟩ := fixedMask a stable.1 m idle own
  have same := stalkUnique a₀ mk mj (eq.trans id.symm)
  subst j
  have tight := interior a m idle own direct fee scope
  have tag := anchored a₀ bank mk on tight
  have ti := oldTip_exact a₀ mk eq
  have dk := Slice.docket a₀.state.mounted.st a₀.state.mounted.stock.cab
  have tipOn := (dk.both mk).1
  have base := a₀.state.mounted.st.escrow.loc.scope
  obtain ⟨r,_,_,root⟩ := Gauge.Word.common a₀.state.mounted.stock.cab.top mk
  refine ⟨.inr ⟨base k mk i on,by rw [ti];exact base k mk _ tipOn⟩,?_,?_⟩
  · simp only [firstPrice,secondPrice,active,key,ite_eq_right direct,decide_eq_true direct,
      ite_true,ti,charge,root i on,root _ tipOn]
    unfold relPrice at *
    grind only
  intro p bud bl
  obtain ⟨v,body,bd⟩ := Signed.exposed h.big h.even h.legal h.reached m idle
  rw [←fee] at tag
  obtain ⟨f,ft,fb⟩:=Signed.route a.state.toRoundInvariant m idle own direct
  have four (l : Nat) : -4≤f l ∧ f l≤4 := by
    by_cases e : f l=0
    · omega
    rw [(fb l e).2.2,ForestLine.coeff,ParityGrowth.sign]
    split <;> decide
  have equiv := unique tag ft (by
    intro j _
    have := small z buf (grand u) i j
    have := small z buf (grand u) (tip z.book k) j
    have := four j;omega)
  have agree (l : Nat) (lt : l<grand u) : value z x buf (grand u) i p l=v l := by
    have cal := joined tag (negative (joined body bud))
    rw [show x.line.desk.s.g.h i+x.book.p (boss x i)+(x.line.desk.s.g.h i+x.book.p (boss x i))+
      -((x.line.desk.s.g.h i+x.line.desk.s.g.h i)+(x.book.p (boss x i)+x.book.p (boss x i)))=
      (0:Lex P)+0 by grind only] at cal
    have e := (exactAux (V:=(0:Lex P)) cal (by
      intro j mj
      have := equiv j (List.mem_range.mp mj)
      have := four j
      have := bl j;have := bd j
      omega)).mp rfl l (List.mem_range.mpr lt)
    simp only [value,firstDigit,secondDigit,active,ite_eq_right direct,
      decide_eq_true direct,ite_true,ti]
    omega
  constructor
  · unfold Tagged
    rw [ParityNest.code_eq (g:=v) (fun l m => agree l (List.mem_range.mp m))]
    exact body
  intro l
  by_cases lt : l<grand u
  · rw [agree l lt];exact bd l
  simp only [value,firstDigit,secondDigit,active,ite_eq_right direct,
    decide_eq_true direct,ite_true,ti,commonRow,
    WordAudit.Anchor.zero (outside:=Or.inl (Nat.le_of_not_lt lt))]
  have := bl l;omega

def leftTokens (z : Sheet F P) : List (Option Nat) := none::(axes z).map some

def rightTokens (z : Sheet F P) (rs : List (Invoice F P)) :=
  let keys := catalog z rs
  keys.map (fun a => (true,a)) ++ keys.map (fun a => (false,a))

def axisToken (x : Sheet F P) (i : Nat) := if i=boss x i then none else some i

theorem phase {c₀ : Cursor sc u} {rs : List (Invoice F P)}
    (work : Phase c₀ rs) (bank : LowBank sc (grand u) c₀.x.book buf) :
    (leftTokens c₀.x).length+(rightTokens (contactAt c₀).x rs).length ≤ 894*grand u+1 ∧
    ∀ x, (x=(contactAt c₀).x ∨ ∃r∈rs,x=r.tick.base) →
      Enabled T sc u x → ∀ i∈axes x, x.line.desk.s.g.role i=.idle →
      axisToken x i ∈ leftTokens c₀.x ∧
      (active x i,key x i) ∈ rightTokens (contactAt c₀).x rs ∧
      firstPrice c₀.x i (boss x i) + secondPrice c₀.x (active x i) (key x i) =
        -x.line.desk.s.g.h i ∧
      ∃p, Tagged sc (List.range (grand u)) (x.book.p (boss x i)) p ∧
        (∀l,-12≤p l ∧ p l≤12) ∧
        Tagged sc (List.range (grand u)) (x.line.desk.s.g.h i) (value c₀.x x buf (grand u) i p) ∧
        ∀l,-12≤value c₀.x x buf (grand u) i p l ∧ value c₀.x x buf (grand u) i p l≤12 := by
  obtain ⟨cost,final,all⟩ := phaseCenters work
  obtain ⟨fin,stay⟩ := stablePhase work
  constructor
  · obtain ⟨D,_,_,_,⟨_,act⟩,_⟩:=work.trace
    have size : (axes c₀.x).length ≤ 6*grand u := (c₀.ok.state.bounded act).2
    simp only [leftTokens,rightTokens,List.length_cons,List.length_append,List.length_map]
    omega
  intro x loc h i m idle
  have invariants : Stable c₀.x.book x ∧ centers x ⊆ catalog (contactAt c₀).x rs := by
    rcases loc with rfl|⟨r,mr,rfl⟩
    · exact ⟨fin,final⟩
    exact ⟨stay r mr,all r mr⟩
  obtain ⟨member,price,digits⟩ := resolve h c₀.ok invariants.1 bank m idle
  obtain ⟨hit,dm,di,pay⟩ := center h.reached.authorized.1 m idle
  obtain ⟨p,pTag,pBound⟩ := Signed.exposed h.big h.even h.legal h.reached dm di
  rw [pay] at pTag
  refine ⟨?_,?_,price,p,pTag,pBound,digits p pTag pBound⟩
  · unfold axisToken leftTokens
    split
    · exact List.mem_cons_self
    next bad => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,(member.resolve_left bad).1,rfl⟩)
  unfold rightTokens
  cases active x i with
  | false => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,invariants.2 hit,rfl⟩)
  | true => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,invariants.2 hit,rfl⟩)

#print axioms resolve
#print axioms phase
#print axioms smallPair
end WordOrbit.Raw.Affine
