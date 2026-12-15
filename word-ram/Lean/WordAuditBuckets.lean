import WordAuditPairs
namespace WordAudit.Pairs
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open BoardWalk
theorem Realized.large (r:Realized sc u x k t) (m:grand u+j∈(Q).units):
    j∈t.children ∧ (Q).base (grand u+j)=x.book.stalk j:=by
  obtain ⟨child,eq⟩:=Chrono.Trail.big (a₀:=r.pre) r.sites m
  have dock:=Slice.docket r.pre.state.mounted.st r.pre.state.mounted.stock.cab
  rw [r.children]
  exact ⟨List.mem_filter.mpr ⟨List.mem_reverse.mpr child.key,
    (asked dock r.sites.mem child.key).mpr child⟩,eq⟩

def slots (u:Input F P) (x:Sheet F P) (k:Nat) (t:WordAudit.Tick F P)
    (M:Mem b) (name:Nat→Nat):List Nat:=
  ((List.range (grand u)).filter (free M name x k)) ++
  (t.children.reverse.filter (fun j=>(response u x j k t name).isSome)).map (grand u+·)

theorem selected (r:Realized sc u x k t) (n:Nat):
    (response u x n k t name).isSome=true ↔ grand u+n∈(Q).units:=by
  simp [response,r.unit]

theorem slot_eq (r:Realized sc u x k t) (p:Anchor.Witness sc u x k M name) :
    d∈slots u x k t M name ↔ d∈(Q).units:=by
  simp only [slots,List.mem_append,List.mem_filter,List.mem_range,List.mem_map,List.mem_reverse]
  constructor
  · rintro (⟨lo,ok⟩|⟨j,⟨_,ok⟩,rfl⟩)
    · exact (flat r p lo).mp ok
    exact (selected r _).mp ok
  intro m
  by_cases lo:d<grand u
  · exact .inl ⟨lo,(flat r p lo).mpr m⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
  exact .inr ⟨j,⟨(r.large m).1,(selected r _).mpr m⟩,rfl⟩

theorem endpoints {q:Tiles} {G:ParityBR.Graph Nat} (lay:q.Layout G) (m:d∈q.units) :
    (q.base d∈q.ports ∧ q.base d≠q.t ∧ q.key (q.base d)=d ∧ q.pair (q.base d)=q.port d) ∧
    (q.port d∈q.ports ∧ q.port d≠q.t ∧ q.key (q.port d)=d ∧ q.pair (q.port d)=q.base d) ∧
    q.base d≠q.port d:=by
  have first:=(lay.anchor _ m).2.2
  have second:=(lay.portKey m).2.2.1
  have across:q.Across (q.base d) (q.port d):=by
    unfold Tiles.Across
    rw [first]
    exact ⟨second,m,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨b,c,e,f⟩:=lay.pairFacts across
  obtain ⟨p,q,_,r⟩:=lay.pairFacts across.swap
  exact ⟨⟨b,c,first,f⟩,⟨p,q,second,r⟩,e⟩

theorem ports (r:Realized sc u x k t) (p:Anchor.Witness sc u x k M name) :
    i∈(Q).ports ↔ i=(Q).t ∨
      ∃d∈slots u x k t M name, i=(Q).base d ∨ i=(Q).port d:=by
  have lay:(Q).Layout _:=r.sites.lay
  constructor
  · intro m
    obtain ⟨cell,v⟩:=Tiles.listed.mp m
    by_cases tip:i=(Q).t
    · exact .inl tip
    exact .inr ⟨_,(slot_eq r p).mpr (lay.covered _ cell tip),Or.resolve_left v tip⟩
  rintro (rfl|⟨d,md,h⟩)
  · exact Tiles.listed.mpr ⟨lay.tip,.inl rfl⟩
  have pair:=endpoints lay ((slot_eq r p).mp md)
  rcases h with rfl|rfl
  · exact pair.1.1
  exact pair.2.1.1

#print axioms ports
#print axioms endpoints
end WordAudit.Pairs
