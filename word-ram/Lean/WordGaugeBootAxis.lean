import WordGaugeHeaderCPU
/-! The exact *order*, not just the membership, of the two pivot lists.
A constant number of streaming intervals and four deferred endpoints suffice. -/
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

def singles (l h v : Nat) := (List.range' l (h-l)).map (fun i=>2*i+v)
def doubles (l h : Nat) := List.range' (2*l) (2*h-2*l)
def rowList (c m _l a z t r : Nat) :=
  [t,r] ++ singles c a 0 ++ singles (a+1) z 0 ++ singles (z+1) m 0
def colList (c m l a z : Nat) :=
  [2*a,2*z] ++ doubles 0 l ++ doubles (l+1) c ++ singles c m 1

theorem spanSplit (p : l≤i) (q : i<h) :
    List.range' l (h-l) = List.range' l (i-l) ++ i::List.range' (i+1) (h-(i+1)) := by
  rw [show h-l=i-l+(h-(i+1)+1) by omega,←List.range'_append_1,show l+(i-l)=i by omega,List.range'_succ]

theorem singleSplit (p : l≤i) (q : i<h) :
    singles l h 0=singles l i 0 ++ (2*i)::singles (i+1) h 0 := by
  unfold singles;rw [spanSplit p q,List.map_append,List.map_cons];rfl

theorem skip (p : l≤i) (_q : i<h) :
    2*i∉singles l i 0 := by
  intro e
  obtain ⟨k,m,eq⟩:=List.mem_map.mp e
  have := List.mem_range'.mp m
  omega

theorem singleCut (p : l≤i) (q : i<h) :
    (singles l h 0).erase (2*i)=singles l i 0++singles (i+1) h 0 := by
  rw [singleSplit p q,List.erase_append_right _ (skip p q),List.erase_cons_head]

theorem rootsAt (u : Input F P) (even : u.m%2=0) :
    roots u=singles (count u) (grand u) 0 ∧
    nonbasis u=doubles 0 (count u)++singles (count u) (grand u) 1 := by
  have b := PortEvent.bounds even
  have gen (v : Nat) : singles (count u) (grand u) v=(List.range u.m).map (fun j=>root u j+v) := by
    apply List.ext_getElem
    · simp [singles,grand]
    intro i l r
    simp only [singles,List.getElem_map,List.getElem_range',List.getElem_range,root]
    omega
  constructor
  · rw [gen];rfl
  rw [nonbasis,ordinaryLabels _ even,gen]
  unfold doubles
  rw [b,Nat.mul_zero,Nat.sub_zero,←List.range_eq_range']
  simp only [ParityLayout.dc,units,List.map_map];rfl

theorem rowEq (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (phase2 u d).B=rowList (count u) (grand u) d.line (count u+d.mate) (count u+d.top)
       (trail u d.line) (lead u d.line) := by
  have a:=o.down
  have z:=o.row
  have b:=PortEvent.bounds even
  have ne : count u+d.mate<count u+d.top := by omega
  have lt : count u+d.top<grand u:=by unfold grand;omega
  have scale (j : Nat) : root u j=2*(count u+j):=by unfold root;omega
  have mem : 2*(count u + d.mate) ∈ singles (count u) (count u+d.top) 0 := by
    rw [singleSplit (Nat.le_add_right ..) ne]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  rw [target_B even o,residual,(rootsAt u even).1,scale,scale,
    singleCut (Nat.le_add_right ..) lt,
    List.erase_append_left _ mem,singleCut (Nat.le_add_right ..) ne]
  simp only [rowList,List.cons_append,List.nil_append,List.append_assoc]

theorem ordinaryCut (p : l<c) (xs : List Nat) :
    (((doubles 0 c)++xs).erase (2*l)).erase (2*l+1)=doubles 0 l++doubles (l+1) c++xs ∧
    (((doubles 0 c)++xs).erase (2*l+1)).erase (2*l)=doubles 0 l++doubles (l+1) c++xs := by
  have split : doubles 0 c=doubles 0 l++(2*l)::(2*l+1)::doubles (l+1) c := by
    unfold doubles
    rw [spanSplit (show 2*0≤2*l by omega) (show 2*l<2*c by omega),
      show 2*c-(2*l+1)=(2*c-2*(l+1))+1 by omega,List.range'_succ,show 2*l+1+1=2*(l+1) by omega]
  have no : 2*l∉doubles 0 l:=fun h=>by have := List.mem_range'.mp h;omega
  have no' : 2*l+1∉doubles 0 l:=fun h=>by have := List.mem_range'.mp h;omega
  rw [split,List.append_assoc,List.cons_append,List.cons_append,List.append_assoc]
  constructor
  · rw [List.erase_append_right _ no,List.erase_cons_head,List.erase_append_right _ no',List.erase_cons_head]
  rw [List.erase_append_right _ no',List.erase_cons_tail (by simp),List.erase_cons_head,
    List.erase_append_right _ no,List.erase_cons_head]

theorem colEq (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (phase2 u d).N=colList (count u) (grand u) d.line (count u+d.mate) (count u+d.top) := by
  have low:=(low_labels even o.line).2
  have ne : root u d.top≠trail u d.line:=by unfold root;omega
  have b:=PortEvent.bounds even
  have scale (j : Nat) : root u j=2*(count u+j):=by unfold root;omega
  change root u d.mate :: (root u d.top :: (nonbasis u).erase (lead u d.line)).erase (trail u d.line)=_
  rw [List.erase_cons_tail (by simpa using ne),scale,scale,(rootsAt u even).2]
  have g:=ordinaryCut o.line (singles (count u) (grand u) 1)
  rcases PortPivot.order u d.line with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y,g.1];simp [colList,List.append_assoc]
  rw [x,y,g.2];simp [colList,List.append_assoc]

#print axioms rowEq
#print axioms colEq
end WordRAM.Native.Pane.Boot
