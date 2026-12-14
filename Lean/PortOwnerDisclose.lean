import PortOwnerVisible
import BoardChronicleDrop
/-! Exactly one row of the disclosure table supplies every newly exposed child marker. Only direct children are exposed even in an arbitrarily deep laminar chain. -/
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


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

theorem appears (h : Shell u g w) (e : Shell u g₁ (forgetKey w k))
    (nd : w.cs.Nodup) (t : Top w k) (inside : w.sets k i=true) :
    headKey (forgetKey w k) i=some j ↔ Child w j k ∧ cabin w j i=true := by
  rw [e.headKey_iff]
  constructor
  · rintro ⟨head,on⟩
    obtain ⟨ne,m⟩:=nd.mem_erase_iff.mp head.1
    have lo := (h.comparable m t.1 (show cabin w j i=true from on) (cabin_iff.mpr (.inl inside))).resolve_right
      (fun sub=>ne (t.2 j m sub))
    refine ⟨⟨m,ne,lo,?_⟩,on⟩
    intro l ml jl _
    by_cases yes : l=k
    · exact .inr yes
    exact .inl (head.2 l (nd.mem_erase_iff.mpr ⟨yes,ml⟩) jl)
  rintro ⟨d,on⟩
  refine ⟨⟨nd.mem_erase_iff.mpr ⟨d.ne,d.key⟩,?_⟩,on⟩
  intro l ml jl
  obtain ⟨ne,m⟩:=nd.mem_erase_iff.mp ml
  have z:=(h.exclusive d.key).2
  have lk:=(h.comparable m t.1 (cabin_iff.mpr (.inl (jl _ z)))
      (cabin_iff.mpr (.inl (d.below _ z)))).resolve_right (fun sub=>ne (t.2 _ m sub))
  exact (d.direct l m jl lk).resolve_right ne

def code (tag : Option Nat) := tag.elim 0 (fun j=>1+j)

theorem Reveal.exact (r : Reveal w k i p)
    (h : Shell u g w) (e : Shell u g₁ (forgetKey w k))
    (nd : w.cs.Nodup) (t : Top w k) (inside : w.sets k i=true) :
    p=code ((headKey (forgetKey w k) i).map (bud w)) := by
  cases eq : headKey (forgetKey w k) i with
  | none =>
    change p=0
    by_cases q : p=0
    · exact q
    obtain ⟨j,d,c⟩:=r.origin q
    have v:=(appears h e nd t inside).mpr ⟨d,c⟩
    rw [eq] at v
    contradiction
  | some j =>
    obtain ⟨d,c⟩:=(appears h e nd t inside).mp eq
    exact r.hit j d c

theorem Floor.read (f : Floor x N R V w) (h : Shell u g w)
    (e : Shell u a₁.shelf (forgetKey w k))
    (nd : w.cs.Nodup) (t : Top w k) (inside : w.sets k i=true) (bound : i<N)
    (net : Network u a₁ ms₁ (forgetKey w k)) (pt : Ports a₁ ms₁ (forgetKey w k))
    (mi : i∈a₁.shelf.axes) :
    x.index (layer V N (w.link k).1+i)=code (ms₁ (a₁.s.g.block i)) := by
  rw [visible e net pt mi]
  exact (f.cells _ t.1 i bound).exact h e nd t inside

theorem Floor.childPreserved [IntModule P] [LE P] (f : Floor x N R V w) (nd : w.cs.Nodup)
    (t : Top w k) : Floor x N R V (forgetKey w k) := by
  refine ⟨f.toBase,?_⟩
  intro j m i p
  have v:=f.cells _ (List.mem_of_mem_erase m) i p
  refine ⟨fun l a c=>v.hit _ ((PortChart.Exit.Chronicle.childDrop nd t m).mp a) c,?_⟩
  intro present
  obtain ⟨l,a,c⟩:=v.origin present
  exact ⟨l,(PortChart.Exit.Chronicle.childDrop nd t m).mpr a,c⟩

#print axioms Floor.read
#print axioms Floor.childPreserved

end PortOwnerView

