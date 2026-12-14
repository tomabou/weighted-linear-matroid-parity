import PortOwnerFrame
/-! The bottom-up inventory reads a single previous crown per raw coordinate. The resulting recorded donor is exactly a direct child, not an arbitrary descendant; no recursive list scan is performed by the machine. -/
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

variable {xs ys zs : List Nat}

def first (w : Books P) (xs : List Nat) (i : Nat) :=
  xs.find? (fun j=>cabin w j i)

def crown (w : Books P) (xs : List Nat) (i : Nat) :=
  code ((first w xs i).map (bud w))

def seen (w : Books P) (xs : List Nat) (k i : Nat) :=
  if w.sets k i then crown w xs i else 0

structure Stack (x : Ctrl F P) (N R V : Nat) (w : Books P) (xs : List Nat) : Prop extends Base x N R V where
  door : x.index (index R N+1)=V+8*(N*N)
  tips : ∀i<N,x.index (crowns V N+i)=crown w xs i
  rowsAt : ∀(ys : List Nat) k zs,xs=ys++k::zs→∀i<N,
    x.index (layer V N (w.link k).1+i)=seen w zs k i

theorem smaller (h : Shell u g w) (eq : w.cs=ys++k::zs) (mj : j∈w.cs)
    (ne : j≠k) (sub : Below w.sets j k) : j∈zs := by
  have ord:=List.pairwise_reverse.mp h.top.order
  rw [eq] at ord mj
  rcases List.mem_append.mp mj with early|late
  · exact False.elim ((List.pairwise_append.mp ord).2.2 _ early _ (List.mem_cons_self) sub)
  exact (List.mem_cons.mp late).resolve_left ne

theorem candidate (h : Shell u g w) (eq : w.cs=ys++k::zs) (on : w.sets k i=true)
    (hit : first w zs i=some j) : Child w j k ∧ cabin w j i=true := by
  have ord:=List.pairwise_reverse.mp h.top.order
  rw [eq] at ord
  have mk : k∈w.cs := by rw [eq];simp
  have has : j∈zs:=List.mem_of_find?_eq_some hit
  have mj : j∈w.cs:=by rw [eq];exact List.mem_append_right _ (List.mem_cons_of_mem _ has)
  have inside : cabin w j i=true:=List.find?_some (p:=fun t=>cabin w t i) hit
  have no := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ has
  have ne : j≠k := by intro e;subst j;exact no (fun _ z=>z)
  have lo := (h.comparable mj mk inside (cabin_iff.mpr (.inl on))).resolve_right no
  refine ⟨⟨mj,ne,lo,?_⟩,inside⟩
  intro l ml jl lk
  by_cases heavy : l=k
  · exact .inr heavy
  have yes:=smaller h eq ml heavy lk
  by_cases tied : l=j
  · exact .inl tied
  exfalso
  have close : cabin w l i=true := cabin_iff.mpr (.inl (h.inside mj ml (Ne.symm tied) jl inside))
  obtain ⟨_,left,right,part,gap⟩:=List.find?_eq_some_iff_append.mp hit
  have body:=(List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
  rw [part] at body yes
  rcases List.mem_append.mp yes with m|m
  · exact Bool.false_ne_true ((show cabin w l i=false from by
      simpa only [Bool.not_eq_true'] using gap l m).symm.trans close)
  exact (List.pairwise_cons.mp (List.pairwise_append.mp body).2.1).1 _
    ((List.mem_cons.mp m).resolve_left tied) jl

theorem reveal (h : Shell u g w) (eq : w.cs=ys++k::zs) (i : Nat) :
    Reveal w k i (seen w zs k i) := by
  have mk : k∈w.cs := by rw [eq];simp
  unfold seen
  by_cases yes : w.sets k i=true
  · rw [ite_eq_left yes,crown]
    cases hit : first w zs i with
    | none =>
      refine ⟨?_,fun nz=>False.elim (nz rfl)⟩
      intro j m z
      exact False.elim (List.find?_eq_none.mp hit j (smaller h eq m.key m.ne m.below) z)
    | some l =>
      obtain ⟨d,a⟩:=candidate h eq yes hit
      refine ⟨?_,fun _=>⟨_,d,a⟩⟩
      intro j m z
      have same : j=l := by
        rcases h.comparable m.key d.key z a with b|b
        · exact ((m.direct _ d.key b d.below).resolve_right d.ne).symm
        exact (d.direct _ m.key b m.below).resolve_right m.ne
      subst j
      rfl
  rw [ite_eq_right yes]
  exact ⟨fun _ m z=>False.elim (yes (h.inside m.key mk m.ne m.below z)),
    fun nz=>False.elim (nz rfl)⟩

theorem Stack.done (a : Stack x N R V w w.cs) (h : Shell u g w) : Cached x N R V w := by
  refine ⟨⟨a.toBase,?_⟩,a.door,a.tips⟩
  intro k mk i ib
  obtain ⟨ys,zs,e⟩:=List.append_of_mem mk
  rw [a.rowsAt ys k zs e _ ib]
  exact reveal h e i

#print axioms Stack.done

end PortOwnerView

