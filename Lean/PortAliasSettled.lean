import PortAliasVault
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Sender digit witnesses on a compressed set of hidden ports. No
signed port, exposed real or candidate is chosen afresh. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}

open Reopen.Gauge
open ParityShieldPort (depth)
open ForestChain (Node Good)
open ForestLine (Touch)

theorem ancestor (a b : Alias) (mk : k∈w.cs) :
    ancestorPay (ledger a b w) (b.put k)=ancestorPay w k := by
  have eq (xs : List Nat) :
      depth (ledger a b w).sets (ledger a b w).q (xs.map b.put) (a.put (bud w k)) =
      depth w.sets w.q xs (bud w k) := by
    induction xs with
    | nil => rfl
    | cons l L ih =>
      rw [List.map_cons,depth,depth,ih];simp only [ledger,b.decode,a.decode]
  rw [ancestorPay,bud_eq _ _ mk]
  exact eq _

theorem start_eq (a b : Alias) (mk : k∈w.cs) :
    Gauge.start (ledger a b w) (b.put k)=Gauge.start w k := by
  rw [Gauge.start,ancestor _ _ mk,bud_eq _ _ mk,height_eq,a.decode,Gauge.start]

theorem Fixed.even (p : Fixed u a) (ev : u.m%2=0) (m : i∈List.range (grand u)) :
    a.get (2*i)=2*i := by
  apply p.back
  rw [graph,fullLabels _ ev,←totalColumns _ ev,List.mem_range]
  rw [List.mem_range] at m
  omega

theorem rebaseGood {A B : Nat→Prop} {ls : List Nat} {f σ : Nat→Int}
    (sub : ∀i∈ls,A i→B i) (v : Good ls σ A f) : Good ls σ B f := by
  refine ⟨v.live,?_,v.small⟩
  intro i ne
  have d:=v.used i ne
  exact ⟨sub _ d.2.1 d.1,d.2⟩

def rebaseNode (a : Alias) {A B : Nat→Prop} {ls : List Nat}
    (sub : ∀i∈ls,A i→B i) (v : Node Nat ls A) : Node Nat ls B where
  live i := v.live (a.get i)
  tag i := v.tag (a.get i)
  good _ h := rebaseGood sub (v.good _ h)
  sep _ _ h m z := a.get_eq.mp (v.sep _ _ h m z)

theorem Fixed.local (p : Fixed u a) (ev : u.m%2=0) (b : Alias) (mk : k∈w.cs)
    (v : Gauge.Local sc u L w routes k) :
    Gauge.Local sc u L (ledger a b w) (paths a b routes) (b.put k) := by
  have sub : ∀j∈List.range (grand u),place w k j→place (ledger a b w) (b.put k) j := by
    intro j m yes
    simpa only [place,ledger,b.decode,p.even ev m] using yes
  obtain ⟨r,m⟩:=v.occupied
  obtain ⟨nd,all,norm,pr⟩:=v.node
  refine ⟨?_,⟨a.put r,?_⟩,⟨rebaseNode a sub nd,?_,?_,?_⟩⟩
  · intro i mi
    simp only [paths,b.decode,a.inverse] at mi
    simpa only [ledger,b.decode] using v.inner _ mi
  · simpa only [paths,b.decode,a.mem] using m
  · intro i
    simp only [rebaseNode,paths,b.decode,a.inverse,all]
  · exact fun _ h=>rebaseGood sub (norm _ h)
  intro i m
  rw [height_eq,start_eq _ _ mk]
  exact pr _ m

theorem visible (a b : Alias) (mk : k∈w.cs) :
    exposed (chart a g) (ledger a b w) (b.put k) i ↔ exposed g w k (a.get i) := by
  constructor
  · rintro ⟨j,out,hit⟩
    refine ⟨a.get j,?_,hit⟩
    simpa only [a.encode] using (cabin_eq (i:=a.get j) a b mk).symm.trans (by rw [a.encode];exact out)
  rintro ⟨j,out,hit⟩
  refine ⟨a.put j,(cabin_eq a b mk).trans out,?_⟩
  simpa only [chart,matrix,Touch,a.decode] using hit

theorem Fixed.settled (p : Fixed u a) (ev : u.m%2=0) (b : Alias) (mk : k∈w.cs)
    (v : Settled sc u g w routes k) :
    Settled sc u (chart a g) (ledger a b w) (paths a b routes) (b.put k) := by
  refine ⟨p.local ev b mk v.1,?_⟩
  intro i on hit
  rw [visible _ _ mk] at hit
  simp only [paths,b.decode,a.inverse]
  simp only [ledger,b.decode] at on
  exact v.2 _ on hit

theorem Fixed.allSettled (p : Fixed u a) (ev : u.m%2=0) (b : Alias)
    (v : ∀k∈w.cs,Settled sc u g w routes k) :
    ∀k∈(ledger a b w).cs,Settled sc u (chart a g) (ledger a b w) (paths a b routes) k := by
  intro k mk
  obtain ⟨l,ml,rfl⟩:=List.mem_map.mp mk
  exact p.settled ev b ml (v _ ml)

#print axioms Fixed.allSettled
end PortChart.Exit.Compact
