import PortOwnerTransaction
/-! The seat file and the exact execution contract. In particular all addresses used by the survey belong to the finite current epoch; no historical logical block ID is added to a tape pointer. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
structure Page (P : Type) where
  T : Nat
  U : Nat
  M : Nat
  C : Nat
  H : Nat
  N : Nat
  S : Nat
  r : Nat
  gate : Nat
  tail : Nat
  xs : Legs
  w : Books P
  k : Nat
  row : Nat→Nat
  flag : Nat→Nat→Nat

variable {job : Page P}
namespace Page
def tip₀ (a : Page P):=tip a.w a.k
def live (a : Page P) (j : Nat):= a.w.sets a.k j=true ∧ j≠a.tip₀
instance (a : Page P) (j : Nat) : Decidable (a.live j) := by unfold live;infer_instance
def chosen (a : Page P) (i : Nat):=selected a.w a.k a.row i
def ids (a : Page P) := seats a.N a.w a.k a.row
def unit (a : Page P) (j : Nat):=2*unpack j (a.row j)
def base (a : Page P) (j : Nat):=stem j (a.row j)
def result (a : Page P) (i : Nat):=probe (a.base i) a.r a.xs
def ink (a : Page P) (j : Nat):=PortClockShift.code
  (stance j (a.base j) (a.row j) (a.flag (a.unit j) j) (a.result j))

theorem on (a : Page P) : i∈a.ids ↔ i<a.N ∧ a.chosen i=true:= List.mem_filter.trans
  (and_congr_left' List.mem_range)
theorem even (hi : i∈job.ids) : i%2=0:=by have eq:=(selection.mp hi).2.1;omega

structure Valid (a : Page P) : Prop where
  room : Grounds a.T a.U a.M a.C a.H a.N
  even : a.N%2=0
  high : a.U+a.N≤a.S
  short : a.r<a.N
  legs : ∀b c,(b,c)∈a.xs→c<a.N
  len : a.xs.length≤a.N
  small : ∀i∈a.ids,a.base i<a.N
  own : ∀i,i<a.N→a.live i→a.unit i∈a.ids ∧ a.row (a.unit i)=a.row i

theorem baseEq (p : Valid job) (hj : j<job.N) (live : job.live j) :
    job.base (job.unit j)=job.base j := by
  unfold base
  rw [(p.own _ hj live).2]
  unfold unit unpack stem
  by_cases e:job.row j=0
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e];omega
  rw [ite_eq_right e,ite_eq_right e]

theorem pointed (p : Valid job) (hi : i∈job.ids) (hj : j<job.N) :
    fits i (job.row i) j job.tip₀ (job.w.sets job.k j).toNat (job.row j) ↔
    job.live j ∧ job.unit j=i := by
  have sel:=(selection.mp hi).2.1
  simp only [fits,Bool.toNat_eq_one,live]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨⟨a,b⟩,?_⟩
    rw [unit,c,unpack]
    rw [unpack] at sel
    split <;> split at sel <;>omega
  rintro ⟨⟨a,b⟩,eq⟩
  have own:=(p.own _ hj ⟨a,b⟩).2
  rw [eq] at own
  refine ⟨a,b,own.symm,?_⟩
  unfold unit unpack at eq
  split at eq <;>omega

structure InputAt (a : Page P) (x : Ctrl F P) : Prop where
  fixed : Fixed x a.T a.U a.M a.C a.H a.N
  stated : Stated x a.S a.r a.gate a.tip₀ a.tail a.xs
  marks : ∀j,j<a.N→x.index (a.M+j)=(a.w.sets a.k j).toNat
  rows : ∀j,j<a.N→x.index (a.C+j)=a.row j
  ink : ∀i∈a.ids,let W:=stripe x (a.row i) a.M a.H (a.base i); a.U+a.N≤W ∧ ∀j,j<a.N→x.index (W+j)=a.flag i j

theorem InputAt.hit (v : InputAt job x) (p : Valid job) (hi : i∈job.ids) (hj : j<job.N) :
    hitAt x i (job.row i) job.tip₀ j (job.M+j) (job.C+j) ↔ job.live j ∧ job.unit j=i := by
  rw [hitAt,v.marks _ hj,v.rows _ hj]
  exact pointed p hi hj

theorem InputAt.tone (v : InputAt job x) (p : Valid job) (hi : i∈job.ids)
    (hj : j<job.N) (on : job.live j) (eq : job.unit j=i) :
    color x j (job.base i) (job.row i)
      (stripe x (job.row i) job.M job.H (job.base i)+j) (job.result i)=job.ink j := by
  rw [color,(v.ink _ hi).2 _ hj,←eq,baseEq p hj on,(p.own _ hj on).2,result,baseEq p hj on]
  rfl

theorem InputAt.move (v : InputAt job x) (p : Valid job)
    (keep : ∀l,spare l→l<job.T ∨ job.U+job.N≤l→y.index l=x.index l) : InputAt job y := by
  obtain ⟨lo,mid,high,row,host⟩:=p.room
  have last:=p.high
  have h (l : Nat) (v : l≤22 ∧ l≠11 ∨ 30≤l ∧ l≤35) := keep l
    (by unfold spare;omega) (by omega)
  have up (l : Nat) (v : job.U+job.N≤l):=keep l (by unfold spare;omega) (.inr v)
  refine ⟨v.fixed.move (fun _ _ _=>h _ (by omega)),⟨(h _ (by decide)).trans v.stated.left,
    (h _ (by decide)).trans v.stated.right,(h _ (by decide)).trans v.stated.stem,
    (h _ (by decide)).trans v.stated.gate,(h _ (by decide)).trans v.stated.tip,
    (h _ (by decide)).trans v.stated.mate,
    v.stated.source.copy (fun l sl _=>up l (by omega))⟩,
    fun _ hj=>(up _ (by omega)).trans (v.marks _ hj),
    fun _ hj=>(up _ (by omega)).trans (v.rows _ hj),?_⟩
  intro i hi
  dsimp only
  have eq : stripe y (job.row i) job.M job.H (job.base i)=
      stripe x (job.row i) job.M job.H (job.base i):=by rw [stripe,stripe,up _ (by omega)]
  rw [eq]
  obtain ⟨l,b⟩:=v.ink i hi
  exact ⟨l,fun _ hj=>(up _ (by omega)).trans (b _ hj)⟩

#print axioms pointed
#print axioms InputAt.tone
end Page

end Arm

end PortOwnerView

/-! An exact compositional receipt for a segment of the linear-disclosure loop. The owner and role writes are disjoint across different selected seats. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page
variable {seen tail : List Nat}

def stable (i : Nat):=i≠11 ∧ (i≤17 ∨ 30≤i ∧ i≤35 ∨49≤i)
def retained (a : Page P) (l : Nat):= stable l ∧
  (l<a.T ∨ a.T+2*a.N≤l) ∧ (l<a.T+2*a.N ∨ a.T+6*a.N≤l) ∧
  (l<a.T+8*a.N ∨ a.T+9*a.N≤l) ∧ (l<a.U ∨ a.U+a.N≤l)

structure Receipt (a : Page P) (x y : Ctrl F P) (seen : List Nat) : Prop where
  slot : ∀j,j<a.N→y.index (PortArm.slot a.T j)=
    if a.live j ∧ a.unit j∈seen then cell a.T a.N (a.unit j) else x.index (PortArm.slot a.T j)
  role : ∀j,j<a.N→y.index (a.U+j)=
    if a.live j ∧ a.unit j∈seen then a.ink j else x.index (a.U+j)
  tag : ∀j,j<a.N→y.index (bank a.T a.N+j)=
    if 2*j∈seen then a.row (2*j) else x.index (bank a.T a.N+j)
  link : ∀j,j<a.N→y.index (owner a.T a.N j+1)=
    if 2*j∈seen then earlier (a.result (2*j)) a.T (x.index (owner a.T a.N j+1))
    else x.index (owner a.T a.N j+1)
  gate : ∀j,j<a.N→y.index (owner a.T a.N j+2)=
    if 2*j∈seen then inlet (a.result (2*j)) (x.index (owner a.T a.N j+2))
    else x.index (owner a.T a.N j+2)
  name : ∀j,j<a.N→y.index (PortArm.slot a.T j+1)=x.index (PortArm.slot a.T j+1)
  index : ∀j,j<a.N→y.index (owner a.T a.N j+3)=x.index (owner a.T a.N j+3)
  keep : ∀l,a.retained l→y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Receipt.same (p : Valid job) (h : ∀l,stable l→y.index l=x.index l)
    (hf : y.field=x.field) (hv : y.value=x.value) (hr : y.result=x.result) :
    Receipt job x y []:=by
  obtain ⟨lo,mid,_⟩:=p.room
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ hl=>h _ hl.1,hf,hv,hr⟩ <;>
    intro j hj <;> (try simp only [List.not_mem_nil,and_false,↓reduceIte]) <;>
    apply h <;> unfold stable <;> (try simp only [PortArm.slot,owner,bank]) <;>omega

theorem Receipt.compose (a : Receipt job x y seen) (b : Receipt job y z tail) :
    Receipt job x z (seen++tail):=by
  refine ⟨?_,?_,?_,?_,?_,fun _ hj=>(b.name _ hj).trans (a.name _ hj),
    fun _ hj=>(b.index _ hj).trans (a.index _ hj),fun _ h=>(b.keep _ h).trans (a.keep _ h),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩
  · intro j hj
    rw [b.slot _ hj,a.slot _ hj]
    by_cases on:job.live j <;>by_cases p:job.unit j∈seen <;>by_cases q:job.unit j∈tail <;>
      simp [List.mem_append,on,p,q]
  · intro j hj
    rw [b.role _ hj,a.role _ hj]
    by_cases on:job.live j <;>by_cases p:job.unit j∈seen <;>by_cases q:job.unit j∈tail <;>
      simp [List.mem_append,on,p,q]
  · intro j hj
    rw [b.tag _ hj,a.tag _ hj]
    by_cases p:2*j∈seen <;>by_cases q:2*j∈tail <;> simp [List.mem_append,p,q]
  · intro j hj
    rw [b.link _ hj,a.link _ hj]
    by_cases p:2*j∈seen <;>by_cases q:2*j∈tail <;> cases job.result (2*j) <;>
      simp [List.mem_append,p,q,earlier]
  intro j hj
  rw [b.gate _ hj,a.gate _ hj]
  by_cases p:2*j∈seen <;>by_cases q:2*j∈tail <;> cases job.result (2*j) <;>
    simp [List.mem_append,p,q,inlet]

#print axioms Receipt.compose
end Page

end Arm

end PortOwnerView

/-! A physical transaction produces the logical single-seat receipt, including dormant units and direct children whose bud is odd. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page

theorem Receipt.one (p : Valid job) (v : InputAt job x) (hi : i∈job.ids)
    (event : Entered x y job.T job.U job.M job.C job.H job.N i (job.row i)
      job.tip₀ job.r job.xs) : Receipt job x y [i] := by
  obtain ⟨a,b,_,_,_⟩:=p.room
  have lo:=(job.on.mp hi).1
  have parity:=even hi
  have hold (l : Nat) (ll : job.T≤l)
      (slot₀ : l≠stamp job.T job.N i) (prev : l≠cell job.T job.N i+1)
      (gate : l≠cell job.T job.N i+2) (slots : ∀j,j<job.N→l≠job.T+2*j ∧ l≠job.U+j) :
      y.index l=x.index l:=event.keep _ (by unfold spare;omega) slot₀ prev gate slots
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,event.field,event.val,event.res⟩
  · intro j hj
    rw [PortArm.slot,event.painted.1 j hj]
    simp only [v.hit p hi hj,List.mem_singleton]
    split
    next ok =>rw [ok.2]
    rfl
  · intro j hj
    rw [event.painted.2 j hj]
    simp only [v.hit p hi hj,List.mem_singleton]
    split
    next ok =>exact v.tone p hi hj ok.1 ok.2
    rfl
  · intro j hj
    simp only [List.mem_singleton]
    split
    next e =>
      subst i
      have eq:=event.tag
      rw [stamp,show (2*j)/2=j by omega] at eq
      exact eq
    apply hold <;> (try simp only [stamp,cell,bank,owner]) <;> (try intros) <;> omega
  · intro j hj
    simp only [List.mem_singleton]
    split
    next e =>
      subst i
      have eq:=event.link
      rw [cell,show (2*j)/2=j by omega] at eq
      exact eq
    apply hold <;> (try simp only [stamp,cell,bank,owner]) <;> (try intros) <;> omega
  · intro j hj
    simp only [List.mem_singleton]
    split
    next e =>
      subst i
      have eq:=event.gate
      rw [cell,show (2*j)/2=j by omega] at eq
      exact eq
    apply hold <;> (try simp only [stamp,cell,bank,owner]) <;> (try intros) <;> omega
  · intro j hj
    apply hold <;> (try simp only [stamp,cell,bank,owner,PortArm.slot]) <;> (try intros) <;> omega
  · intro j hj
    apply hold <;> (try simp only [stamp,cell,bank,owner]) <;> (try intros) <;> omega
  intro l c
  unfold retained stable at c
  apply event.keep <;> (try simp only [spare,stamp,cell,bank,owner]) <;> (try intros) <;> omega

theorem Receipt.resident {seen : List Nat} (p : Valid job) (v : InputAt job x)
    (e : Receipt job x y seen) : InputAt job y := by
  obtain ⟨a,b,_,_,_⟩:=p.room
  have keep (l : Nat) (low : l≤17 ∧ l≠11 ∨ 30≤l ∧ l≤35 ∨ job.U+job.N≤l) : y.index l=x.index l :=
    e.keep l (by unfold retained stable;omega)
  have high (l : Nat) (up : job.U+job.N≤l) := keep l (.inr (.inr up))
  have large:=p.high
  refine ⟨v.fixed.move (fun _ l no=>keep _ (by omega)),⟨(keep _ (by omega)).trans v.stated.left,
    (keep _ (by omega)).trans v.stated.right,(keep _ (by omega)).trans v.stated.stem,
    (keep _ (by omega)).trans v.stated.gate,(keep _ (by omega)).trans v.stated.tip,
    (keep _ (by omega)).trans v.stated.mate,
    v.stated.source.copy (fun l sl _=>high l (by omega))⟩,?_,?_,?_⟩
  · intro i hi
    exact (high _ (by have :=p.room.mask;omega)).trans (v.marks i hi)
  · intro i hi
    exact (high _ (by have :=p.room.row;omega)).trans (v.rows i hi)
  intro j hj
  dsimp only
  have eq : stripe y (job.row j) job.M job.H (job.base j)=
      stripe x (job.row j) job.M job.H (job.base j):=by
    rw [stripe,stripe,high _ (by have :=p.room.hooks;omega)]
  rw [eq]
  obtain ⟨l,b⟩:=v.ink _ hj
  exact ⟨l,fun _ hn=>(high _ (by omega)).trans (b _ hn)⟩

#print axioms Receipt.one
#print axioms Receipt.resident
end Page

end Arm

end PortOwnerView

/-! Each tested physical pair costs constant time. Only the representatives selected by the laminar release predicate invoke a transaction. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page

structure Tabs (a : Page P) (x : Ctrl F P) (k : Nat) : Prop where
  label : x.index 18=2*k
  header : x.index 19=owner a.T a.N k
  stamp : x.index 20=bank a.T a.N+k
  row : x.index 21=a.C+2*k
  mark : x.index 22=a.M+2*k

theorem Tabs.transfer (v : Tabs job x k) (h : ∀i,18≤i→i≤22→y.index i=x.index i) :
    Tabs job y k :=
  ⟨(h _ (by decide) (by decide)).trans v.label,(h _ (by decide) (by decide)).trans v.header,
   (h _ (by decide) (by decide)).trans v.stamp,(h _ (by decide) (by decide)).trans v.row,
   (h _ (by decide) (by decide)).trans v.mark⟩

def bump := block [.inc 18,.inc 18,.inc 19,.inc 19,.inc 19,.inc 19,.inc 20,
  .inc 21,.inc 21,.inc 22,.inc 22]
def openSeat := block [.get 23 21,.get 36 22,.mov 37 18,.inc 37,.mov 38 37,.inc 38]
def fresh : Form:=.both (.atom 36 17) (.both (.neg (.atom 18 34))
  (.either (.atom 23 16) (.either (.atom 23 37) (.atom 23 38))))
def work:=openSeat ;;ₚ fresh.branch transaction (block [])
def scan:=loop (.le 1 18) (work ;;ₚ bump)

theorem bumpRun (sc : Scalars P) (u : Input F P) (p : Valid job) (v : Tabs job x k) :
    ∃y,Runs sc u bump x y 11 ∧ Tabs job y (k+1) ∧ Receipt job x y []:=by
  let y:=after sc x [.inc 18,.inc 18,.inc 19,.inc 19,.inc 19,.inc 19,.inc 20,
    .inc 21,.inc 21,.inc 22,.inc 22]
  refine ⟨y,straight sc u x _,?_,Receipt.same p ?_ rfl rfl rfl⟩
  · constructor <;> simp only [y,after,act,setI,put] <;>
      simp [v.label,v.header,v.stamp,v.row,v.mark,owner] <;>omega
  intro i hi
  unfold stable at hi
  simp [y,after,act,setI,put,show i≠18 by omega,show i≠19 by omega,show i≠20 by omega,
    show i≠21 by omega,show i≠22 by omega]

theorem openSeatRun (sc : Scalars P) (u : Input F P)
    (p : Valid job) (e : InputAt job x) (v : Tabs job x k) (small : 2*k<job.N) :
    ∃y,Runs sc u openSeat x y 6 ∧ Tabs job y k ∧ Receipt job x y [] ∧
      y.index 23=job.row (2*k) ∧ (Form.ok y fresh=true ↔ 2*k∈job.ids) := by
  let y:=after sc x [.get 23 21,.get 36 22,.mov 37 18,.inc 37,.mov 38 37,.inc 38]
  have clear : 49≤job.M+2*k:=by have :=p.room.low;have :=p.room.slots;have :=p.room.mask;omega
  have hold (i : Nat) (hi : i≤22 ∨ 30≤i ∧ i≤35 ∨ 49≤i) : y.index i=x.index i:=by
    simp [y,after,act,setI,put,show i≠23 by omega,show i≠36 by omega,show i≠37 by omega,show i≠38 by omega]
  have t : y.index 23=job.row (2*k):=by simp [y,after,act,setI,put,v.row,e.rows _ small]
  have m : y.index 36=(job.w.sets job.k (2*k)).toNat:=by
    simp [y,after,act,setI,put,v.mark,e.marks _ small,show job.M+2*k≠23 by omega]
  have l : y.index 37=2*k+1:=by simp [y,after,act,setI,put,v.label]
  have r : y.index 38=2*k+2:=by simp [y,after,act,setI,put,v.label]
  refine ⟨y,straight sc u x _,v.transfer (fun _ _ _=>hold _ (by omega)),
    Receipt.same p (fun _ h=>hold _ (by unfold stable at h;omega)) rfl rfl rfl,t,?_⟩
  have s:=(hold _ (by decide)).trans e.fixed.zero
  have w:=(hold _ (by decide)).trans e.fixed.one
  have z:=(hold _ (by decide)).trans e.stated.tip
  have q:=(hold _ (by decide)).trans v.label
  rw [job.on,chosen,selected,decide_eq_true_eq]
  simp only [Form.ok,fresh,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,m,w,t,s,q,z,l,r,Bool.toNat_eq_one,tip₀]
  have eq₁ : 2*k+1=1+2*k:=by omega
  have eq₂ : 2*k+2=2+2*k:=by omega
  have even : 2*k%2=0:=by omega
  simp only [eq₁,eq₂,even,small,true_and]
  grind only

#print axioms bumpRun
#print axioms openSeatRun
end Page

end Arm

end PortOwnerView

/-! The exact all-unit itinerary survey. The sum of expensive scans is the length of the physical representative list, not the shelf width times the number of retirements. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

namespace Page

def ticket (a : Page P) := 105*a.N+37
def pairs (a : Page P) (k n : Nat) := (List.range' (2*k) (2*n)).filter a.chosen
def cost (a : Page P) (k n : Nat) := 34*n+1+a.ticket*(a.pairs k n).length

theorem shape (a : Page P) (k n : Nat) :
    a.pairs k (n+1) =
      (if 2*k∈a.ids then [2*k] else []) ++ a.pairs (k+1) n
      ∨ a.N≤2*k := by
  by_cases h:2*k<a.N
  · left
    have no : a.chosen (2*k+1)=false:=by
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq:=(selected_iff.mp yes).1
      omega
    rw [pairs,pairs,Nat.mul_succ,List.range'_succ,List.range'_succ,List.filter_cons,
      List.filter_cons,no,show 2*(k+1)=2*k+1+1 by omega]
    by_cases val:a.chosen (2*k)=true <;>simp [a.on,val,h]
  exact .inr (by omega)

theorem workRun (sc : Scalars P) (u : Input F P)
    (p : Valid job) (e : InputAt job x) (v : Tabs job x k) (small : 2*k<job.N) :
    let a:=if 2*k∈job.ids then [2*k] else []
    ∃y,Runs sc u work x y (21+job.ticket*a.length) ∧ Tabs job y k ∧ Receipt job x y a := by
  obtain ⟨z,q,t,h,m,c⟩:=openSeatRun sc u p e v small
  dsimp only
  by_cases yes : 2*k∈job.ids
  · rw [ite_eq_left yes]
    have zv:=h.resident p e
    have dh : z.index 19=cell job.T job.N (2*k):=by rw [cell,show (2*k)/2=k by omega,t.header]
    have dt : z.index 20=stamp job.T job.N (2*k):=by rw [stamp,show (2*k)/2=k by omega,t.stamp]
    obtain ⟨y,r,a⟩:=transactionRun sc u zv.fixed zv.stated t.label dh dt m (by omega) small
      p.room p.high p.short p.legs p.len (p.small _ yes) (zv.ink _ yes).1
    have bot:=p.room.low
    have mid:=p.room.slots
    have keep (i : Nat) (l : 18≤i) (r : i≤22) : y.index i=z.index i:=by
      apply a.keep <;> (try simp only [spare,stamp,cell,owner,bank]) <;> (try intros) <;> omega
    refine ⟨y,(q.seq (Form.take (c.mpr yes) r _)).mono ?_,t.transfer keep,
      h.compose (Receipt.one p zv yes a)⟩
    change 6+(105*job.N+37+15)≤21+(105*job.N+37)*1
    omega
  rw [ite_eq_right yes]
  have done : Runs sc u (block []) z z 0:=straight sc u z _
  exact ⟨z,(q.seq (Form.leave (mt c.mp yes) done _)).mono (by simp [fresh,Form.cost]),t,h⟩

theorem scanRun (sc : Scalars P) (u : Input F P) (p : Valid job)
    (n : Nat) (e : InputAt job x) (v : Tabs job x k) (bound : 2*k+2*n=job.N) :
    ∃y,Runs sc u scan x y (job.cost k n) ∧ Receipt job x y (job.pairs k n) := by
  induction n generalizing k x with
  | zero =>
    have test₀ : test x (.le 1 18):=by rw [test,e.fixed.dim,v.label];omega
    refine ⟨x,(Runs.stop sc u test₀ _).mono (by unfold cost;omega),?_⟩
    rw [pairs,Nat.mul_zero,List.range'_zero,List.filter_nil]
    exact Receipt.same p (fun _ _=>rfl) rfl rfl rfl
  | succ n ih =>
    have test₀ : ¬test x (.le 1 18):=by rw [test,e.fixed.dim,v.label];omega
    obtain ⟨w,f,t,a⟩:=workRun sc u p e v (by omega)
    obtain ⟨z,g,u₀,b⟩:=bumpRun sc u p t
    obtain ⟨y,r,d⟩:=ih (b.resident p (a.resident p e)) u₀ (by omega)
    have split₀ := (shape job k n).resolve_right (by omega)
    refine ⟨y,(Runs.again test₀ (f.seq g) r).mono ?_,?_⟩
    · rw [cost,cost,split₀,List.length_append]
      simp only [Nat.mul_add]
      omega
    rw [split₀]
    exact a.compose (b.compose d)

theorem surveyRun (sc : Scalars P) (u : Input F P) (p : Valid job)
    (e : InputAt job x) (v : Tabs job x 0) :
    ∃y,Runs sc u scan x y (17*job.N+1+job.ticket*job.ids.length) ∧
      Receipt job x y job.ids:=by
  have even:=p.even
  obtain ⟨y,r,h⟩:=scanRun sc u p (job.N/2) e v (by omega)
  have eq : job.pairs 0 (job.N/2)=job.ids:=by
    unfold pairs ids seats chosen
    rw [Nat.mul_zero,show 2*(job.N/2)=job.N by omega,List.range_eq_range']
  rw [eq] at h
  rw [cost,eq] at r
  exact ⟨y,r.mono (by omega),h⟩

#print axioms surveyRun
end Page

end Arm

end PortOwnerView

/-! A protected redirect is executable even when all dormant headers are arbitrary. The sole read at owner+1 is textually inside the roster-live, role-plus branch. Repeated writes from the same owner are idempotent. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect
def active : Form:=.both (.neg (.atom 26 16)) (.atom 27 17)
def load:=block [.get 26 21,.get 27 20,.get 28 19,.inc 28]
def edit:=block [.get 29 28] ;;ₚ equal 29 23 (block [.save 28 24]) (block [])
def call:=load ;;ₚ active.branch edit (block [])
def rot (s d a : Nat):=if a=s then d else a
theorem twice (s d a : Nat):rot s d (rot s d a)=rot s d a:=by
  unfold rot
  split <;>simp_all

def lit (x : Ctrl F P) (A U : Nat):=x.index A≠0 ∧ x.index U=1

structure Step (x y : Ctrl F P) (A U B S D : Nat) : Prop where
  positive : lit x A U → y.index B=rot S D (x.index B)
  dark : ¬lit x A U → y.index B=x.index B
  keep : ∀l,l<26 ∨ 29<l→l≠B→y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem editRun (sc : Scalars P) (u : Input F P) (old : x.index 23=S) (new : x.index 24=D)
    (ptr : x.index 28=B) (lo : 49≤B):
    ∃y,Runs sc u edit x y 5 ∧ y.index B=rot S D (x.index B) ∧
      (∀i,i≠29→i≠B→y.index i=x.index i) ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result:=by
  let z:=setI x 29 (x.index (x.index 28))
  have r : Runs sc u (block [.get 29 28]) x z 1:=straight sc u x _
  have rd : z.index 29=x.index B:=by simp [z,setI,put,ptr]
  have os : z.index 23=S:=old
  by_cases h:x.index B=S
  · let y:=setI z B D
    have p : Runs sc u (block [.save 28 24]) z y 1:=by
      have b : z.index 28=B:=ptr
      have d : z.index 24=D:=new
      unfold y
      rw [←b,←d];exact straight sc u z _
    exact ⟨y,(r.seq (Runs.eq (rd.trans (h.trans os.symm)) p _)).mono (by decide),
      (set_eq _ _ _).trans (ite_eq_left h).symm,
      fun _ a b=>(set_ne _ _ b).trans (set_ne _ _ a),rfl,rfl,rfl⟩
  have p : Runs sc u (block []) z z 0:=straight sc u z _
  exact ⟨z,(r.seq (Runs.ne (show z.index 29≠z.index 23 by omega) p _)).mono (by decide),
    (set_ne _ _ (by omega)).trans (ite_eq_right h).symm,fun _ n _=>set_ne _ _ n,rfl,rfl,rfl⟩

theorem callRun (sc : Scalars P) (u : Input F P) (zero : x.index 16=0) (one : x.index 17=1)
    (old : x.index 23=S) (new : x.index 24=D)
    (pos : x.index 19=T) (role : x.index 20=U) (roster : x.index 21=A)
    (mem : x.index T+1=B) (lo : 49≤B) (low : 49≤T) (up : 49≤U) :
    ∃y,Runs sc u call x y 15 ∧ Step x y A U B S D:=by
  let z:=after sc x [.get 26 21,.get 27 20,.get 28 19,.inc 28]
  have r : Runs sc u load x z 4:=straight sc u x _
  have keep (i : Nat) (hi : i<26 ∨ 28<i) : z.index i=x.index i:=by
    simp [z,after,act,setI,put,show i≠26 by omega,show i≠27 by omega,show i≠28 by omega]
  have b : z.index 28=B:=by
    simp [z,after,act,setI,put,pos,show T≠26 by omega,show T≠27 by omega,mem]
  have p : z.index 26=x.index A:=by simp [z,after,act,setI,put,roster]
  have q : z.index 27=x.index U:=by simp [z,after,act,setI,put,role,show U≠26 by omega]
  have check : Form.ok z active=true ↔ lit x A U:=by
    simp [active,Form.ok,p,q,keep 16 (by decide),keep 17 (by decide),zero,one,lit]
  by_cases h:lit x A U
  · obtain ⟨y,u₀,e,s,f,v,t⟩:=editRun sc u ((keep _ (by decide)).trans old)
      ((keep _ (by decide)).trans new) b lo
    exact ⟨y,r.seq (Form.take (check.mpr h) u₀ _),fun _=>e.trans
      (congrArg (rot S D) (keep _ (by omega))),fun no=>False.elim (no h),
      fun i v ne=>(s _ (by omega) ne).trans (keep _ (by omega)),f,v,t⟩
  have save : Runs sc u (block []) z z 0:=straight sc u z _
  exact ⟨z,(r.seq (Form.leave (mt check.mp h) save _)).mono (by decide),
    fun yes=>False.elim (h yes),fun _=>keep _ (by omega),fun i h _=>keep i (by omega),rfl,rfl,rfl⟩

#print axioms callRun
end Redirect

end Arm

end PortOwnerView

