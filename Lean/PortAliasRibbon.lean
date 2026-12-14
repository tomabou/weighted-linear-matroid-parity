import PortAliasArchive
import PortChartGaugeBackupRead
import PortChartGaugeYardLoad
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The in-place raw address passes need only a threshold on real
labels and two stride-two counters. The physical order of the old and
new cards is opposite the normalized key order. -/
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


open Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open ForestLine (Touch)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


open PortGauge
open FiveStore (Store eval)
variable {N d m : Nat} {ls : List Nat} {st : Store F}

inductive Ribbon (n N : Nat) (a : Alias) : Nat → List Nat → Prop
  | nil {i : Nat} : Ribbon n N a i []
  | base {i d : Nat} {L : List Nat} (m : i<n) (raw : i<N) (keep : a.put i=i) (p : Ribbon n N a d L) :
      Ribbon n N a d (i::L)
  | link {i d : Nat} {L : List Nat} (m : n≤i) (raw : i<N) (eq : a.put i=d) (bound : d<N)
      (p : Ribbon n N a (d+2) L) : Ribbon n N a d (i::L)

theorem Ribbon.bounds (r : Ribbon n N a d L) (m : i∈L) : i<N ∧ a.put i<N := by
  induction r with
  | nil => contradiction
  | base _ raw keep _ ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨raw,keep.symm ▸ raw⟩
    exact ih e
  | link _ raw eq bound _ ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨raw,eq.symm ▸ bound⟩
    exact ih e

theorem Ribbon.prepend (r : Ribbon n N a d L) (m : ∀i∈K,i<n ∧ i<N ∧ a.put i=i) :
    Ribbon n N a d (K++L) := by
  induction K with
  | nil => exact r
  | cons i K ih =>
    obtain ⟨p,q,e⟩:=m i List.mem_cons_self
    exact .base p q e (ih (fun _ v=>m _ (List.mem_cons_of_mem _ v)))

theorem Ribbon.endpoints {f : Nat→Nat}
    (r : L.map b.put=List.range' k L.length)
    (m : ∀i∈L,n≤f i ∧ f i<N ∧ a.put (f i)=d+2*b.put i ∧ a.put (f i)<N) :
    Ribbon n N a (d+2*k) (L.map f) := by
  induction L generalizing k with
  | nil => exact .nil
  | cons i L ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at r
    obtain ⟨p,q,e,bound⟩:=m i List.mem_cons_self
    rw [r.1] at e
    exact .link p q e (by omega) (by
      rw [show d+2*k+2=d+2*(k+1) by omega]
      exact ih r.2 (fun _ v=>m _ (List.mem_cons_of_mem _ v)))

namespace Indexed
variable (h : Indexed n g w) (dim : ∀i∈g.axes,i<N)
include h dim

theorem limit : capacity n w≤N := by
  have t:=PortLedger.placed (xs:=g.axes) (ys:=List.range N)
    ⟨h.disjoint,fun _ m=>List.mem_range.mpr (dim _ m)⟩
  rw [←h.all.length_eq,count,List.length_range] at t
  exact t

theorem rails :
    Ribbon n N (axis n w) n g.rows ∧ Ribbon n N (axis n w) (n+1) g.cols := by
  let a:=axis n w
  let b:=cut w
  have real (i : Nat) (m : i∈g.B++g.N) : i<n ∧ i<N ∧ a.put i=i := by
    have hi:=List.mem_range.mp (h.real.mem_iff.mpr m)
    have d:=h.limit dim
    unfold capacity at d
    exact ⟨hi,by omega,h.fixed hi⟩
  have key (i : Nat) (m : i∈w.cs) :
      n≤(w.link i).1 ∧ n≤(w.link i).2 ∧ (w.link i).1<N ∧ (w.link i).2<N ∧
        a.put (w.link i).1<N ∧ a.put (w.link i).2<N := by
    have dm:=h.limit dim
    have k:=(h.cutSmall).mpr m
    have p:=h.links m
    have r:=List.mem_map_of_mem (f:=w.link) m
    have first : (w.link i).1∈g.D := by rw [h.layout.1];exact List.mem_map_of_mem r
    have last : (w.link i).2∈g.E := by rw [h.layout.2];exact List.mem_map_of_mem r
    have x := dim _ (List.mem_append_left _ (List.mem_append_right _ first))
    have y := dim _ (List.mem_append_right _ (List.mem_append_right _ last))
    have l : n≤(w.link i).1 := Nat.le_of_not_lt (fun small=>by have := h.fixed small;omega)
    have u₁ : n≤(w.link i).2 := Nat.le_of_not_lt (fun small=>by have := h.fixed small;omega)
    unfold capacity at dm
    unfold a
    exact ⟨l,u₁,x,y,by omega,by omega⟩
  have ordered : w.cs.map b.put=List.range' 0 w.cs.length := Alias.ordered 0 h.keys
  constructor
  · apply Ribbon.prepend (K:=g.B) (L:=g.D) _ (fun _ m=>real _ (List.mem_append_left _ m))
    rw [h.layout.1,dr,Books.ds,List.map_map]
    exact Ribbon.endpoints (d:=n) ordered (fun i mi=>
      ⟨(key i mi).1,(key i mi).2.2.1,(h.links mi).1,(key i mi).2.2.2.2.1⟩)
  apply Ribbon.prepend (K:=g.N) (L:=g.E) _ (fun _ m=>real _ (List.mem_append_right _ m))
  rw [h.layout.2,dc,Books.ds,List.map_map]
  exact Ribbon.endpoints (d:=n+1) ordered (fun i mi=>
    ⟨(key i mi).2.1,(key i mi).2.2.2.1,(h.links mi).2.trans (by unfold b;omega),(key i mi).2.2.2.2.2⟩)

end Indexed

def address (N : Nat) (a : Alias) (L : List Nat) (i : Nat) := if a.get i∈L then a.get i else N

theorem readMatrix (a : Alias) (dim : ∀i∈g.axes,i<N) (sp : g.Sparse)
    (data : StencilClipSpec.agrees g.M (eval st) g.rows g.cols) (i j : Nat) :
    Reroll.chart st N (address N a g.rows) (address N a g.cols) i j =
      (chart a g).M i j := by
  change _=g.M (a.get i) (a.get j)
  by_cases r : a.get i∈g.rows
  · by_cases c : a.get j∈g.cols
    · have x:=dim _ (List.mem_append_left _ r)
      have y:=dim _ (List.mem_append_right _ c)
      simp only [Reroll.chart,Reroll.cell,address,if_pos r,if_pos c,if_pos (And.intro x y)]
      exact (data _ r _ c).symm
    have m : g.M (a.get i) (a.get j)=0 := Classical.byContradiction (fun e=>c (sp.2 _ _ e).2)
    simp [Reroll.chart,Reroll.cell,address,c,m]
  have m : g.M (a.get i) (a.get j)=0 := Classical.byContradiction (fun e=>r (sp.2 _ _ e).1)
  simp [Reroll.chart,Reroll.cell,address,r,m]

theorem ranks (nd : w.cs.Nodup) : w.cs.reverse.map (cut w).put=(List.range w.cs.length).reverse := by
  rw [List.map_reverse,cut,Alias.first nd]

#print axioms Indexed.rails
#print axioms readMatrix
#print axioms ranks
end PortChart.Exit.Compact
