import PortScrubAgenda

/-! Layout: target records, bounded pointer stack, then literal
four-word shear descriptors for the existing matrix driver. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}

def cell (M i : Nat) := M+4*i
def pad (M N : Nat) := M+4*N
def post (M N : Nat) := M+5*N
def stop (M N : Nat) := M+9*N

structure Line (x : Ctrl F P) (A : Nat) (e : Cue) : Prop where
  donor : x.index A=e.donor
  stem : x.index (A+1)=e.stem
  target : x.index (A+2)=e.target
  branch : x.index (A+3)=tag e

theorem emitted (old : words (tape x) A cs) (e : Cue)
    (last : Line x (A+4*cs.length) e) :
    words (tape x) A (cs++[e]) := by
  induction cs generalizing A with
  | nil => exact ⟨last.donor,last.stem,last.target,last.branch,True.intro⟩
  | cons a cs ih =>
    refine ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,ih old.2.2.2.2 ?_⟩
    rw [show A+4+4*cs.length=A+4*(a::cs).length by simp;omega]
    exact last

theorem recordKeep (h : words (tape x) A cs)
    (same : ∀ i,A≤i→i<A+4*cs.length→y.index i=x.index i) :
    words (tape y) A cs := by
  induction cs generalizing A with
  | nil => trivial
  | cons a cs ih =>
    rw [List.length_cons] at same
    refine ⟨(same _ (by omega) (by omega)).trans h.1,
      (same _ (by omega) (by omega)).trans h.2.1,
      (same _ (by omega) (by omega)).trans h.2.2.1,
      (same _ (by omega) (by omega)).trans h.2.2.2.1,ih h.2.2.2.2 ?_⟩
    exact fun _ lo up=>same _ (by omega) (by omega)

structure Data (x : Ctrl F P) (M : Nat) (e : Cue) : Prop where
  parent : x.index (cell M e.target)=cell M e.stem
  gate : x.index (cell M e.target+2)=e.donor
  flag : x.index (cell M e.target+3)=tag e

structure Sheet (N M : Nat) (x : Ctrl F P) (ps : List Cue) : Prop where
  names : ∀ i,i<N→x.index (cell M i+1)=i
  live : ∀ e∈ps,Data x M e
  drop : ∀ i,i<N→Done ps i→x.index (cell M i)=0

structure Cursor (N M k : Nat) (x : Ctrl F P) (cs ps : List Cue) : Prop where
  sheet : Sheet N M x ps
  origin : 128≤M
  zero : x.index 11=0
  floor : x.index 12=pad M N
  top : x.index 13=pad M N+k
  last : x.index 26=post M N+4*cs.length
  text : words (tape x) (post M N) cs

def Outside (i : Nat) := i<13 ∨ (15<i ∧ i<17) ∨ (21<i ∧ i≠26)

structure Stable (N M k : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,Outside i→i<M ∨ stop M N≤i ∨ pad M N≤i ∧ i<pad M N+k→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Stable.refl : Stable N M k x x := ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Stable.low (h : Stable N M k x y) (lo : 128≤M) (m : Outside i) (r : i<128) :
    y.index i=x.index i := h.keep _ m (.inl (by omega))

theorem Stable.chain (h : Stable N M k x y) (p : Stable N M l y z) (kl : k≤l) :
    Stable N M k x z := by
  refine ⟨fun i out range=>(p.keep i out ?_).trans (h.keep i out range),
    p.field.trans h.field,p.val.trans h.val,p.res.trans h.res⟩
  omega

theorem Sheet.copy (h : Sheet N M x ps)
    (bound : ∀ e∈ps,e.target<N) (stay : ∀ i,M≤i→i<pad M N→y.index i=x.index i) :
    Sheet N M y ps := by
  unfold pad at stay
  refine ⟨fun i m=>(stay _ (by unfold cell;omega) (by unfold cell;omega)).trans (h.names i m),
    ?_,fun i m off=>(stay _ (by unfold cell;omega) (by unfold cell;omega)).trans (h.drop i m off)⟩
  intro e mem
  have size := bound e mem
  have data := h.live e mem
  exact ⟨(stay _ (by unfold cell;omega) (by unfold cell;omega)).trans data.parent,
    (stay _ (by unfold cell;omega) (by unfold cell;omega)).trans data.gate,
    (stay _ (by unfold cell;omega) (by unfold cell;omega)).trans data.flag⟩

theorem Agenda.stored (h : Agenda es cs ps) (g : DAG N D es) :
    ∀ e∈ps,e.target<N := fun _ m=>(g.legal _ (h.pending m)).2.2

#print axioms emitted
#print axioms recordKeep
#print axioms Stable.refl
#print axioms Stable.low
#print axioms Stable.chain
#print axioms Sheet.copy
#print axioms Agenda.stored

end PortScrub
