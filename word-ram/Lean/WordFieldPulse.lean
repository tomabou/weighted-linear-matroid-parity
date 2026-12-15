import WordFieldPublish
/-! Signed changes at a contact. Keep the two slots of each pair
separate until both arms have been added; in particular a root can
and does contribute an odd coefficient. -/
namespace WordRAM.FieldCPU.Pulse
open Lean.Grind ParityCode PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open ParityBud (ends)
open ForestLine.Executable
open PortController (grand)
set_option linter.unusedSimpArgs false
open ParityPriceRead (Enc)
open PortEpoch.Physical (keys armKeys)
open PortEpoch.Physical.Sparse (raw raw_iff selectedReal reals)
open PortChart.Exit.Reopen.Gauge (Docket)
open ParityShieldPort (depth)
open Reopen (H)
set_option maxRecDepth 6600
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {v : Harvest.Present sc u s w} {routes storage : Nat→List Nat}
  {i j b r k : Nat} {xs ys B : List Nat} {x : Sheet F P}


def unit (B L : List Nat) (i : Nat) : Int := if i∈L then ParityGrowth.sign B i else 0
def digit (B L : List Nat) (i : Nat) := unit B L (2*i)+unit B L (2*i+1)
def cost (u : Input F P) (B L : List Nat) :=
  ParityRoute.code (digit B L) (List.range (grand u))

theorem small : ParityRoute.small (digit B xs) := by
  intro i
  unfold digit unit ParityGrowth.sign
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

theorem node (src : ParityGrowth.source B (i/2)=true) : digit B [i]=ForestPlain.piece B i := by
  funext j
  simp only [digit,unit,List.mem_singleton,ForestPlain.piece,ParityGrowth.digit,src,ite_true]
  by_cases a : 2*j=i
  · rw [ite_eq_left a,ite_eq_right (by omega),ite_eq_left (by omega),a,Int.add_zero]
  by_cases b : 2*j+1=i
  · rw [ite_eq_right a,ite_eq_left b,ite_eq_left (by omega),b,Int.zero_add]
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right (by omega)];rfl

theorem plus (nd : (xs++ys).Nodup) : cost u B (xs++ys)=cost u B xs+cost u B ys := by
  apply ParityChain.code_add
  intro i _
  have add (j : Nat) : unit B (xs++ys) j=unit B xs j+unit B ys j := by
    have no (a : j∈xs) (b : j∈ys) := (List.nodup_append.mp nd).2.2 j a j b rfl
    simp only [unit,List.mem_append]
    grind
  rw [digit,add,add,digit,digit]
  omega

theorem pair (u : Input F P) (even : u.m%2=0) {e:Nat×Nat} (m : e∈graph u) :
    ∃j,j<grand u ∧ e=ParityCode.pair j:=by
  have q:=(bothEnds m).1
  have r : raw u e.1=true:=decide_eq_true q
  have lt:=(raw_iff even _).mp r
  have nd : (ends (graph u)).Nodup := by rw [graph,PortController.fullLabels _ even];exact List.nodup_range
  exact ⟨e.1/2,by omega,commonPair (i:=e.1) nd m
     (PortLaunch.fullPair even (by omega)) (.inl rfl) (by unfold ParityCode.pair;omega)⟩

theorem normal (ok : ∀i<grand u,2*i∈xs ↔ 2*i+1∈xs)
    (clean : ∀i<grand u,2*i∈xs → ParityDefect.single B (ParityCode.pair i)=false) :
    cost u B xs=ParityRoute.code (Slice.digits B xs) (List.range (grand u)) := by
  unfold cost
  suffices ∀L:List Nat,(∀i∈L,i<grand u)→
      ParityRoute.code (digit B xs) L=ParityRoute.code (Slice.digits B xs) L from
    this _ (fun _ m=>List.mem_range.mp m)
  intro L
  induction L with
  | nil => intros;rfl
  | cons i L ih =>
    intro m
    have lt:=m i List.mem_cons_self
    have e : digit B xs i=Slice.digits B xs i:=by
      have a:=ok i lt
      by_cases l : 2*i∈xs
      · have nh:=clean i lt l
        by_cases x:2*i∈B <;> by_cases y:2*i+1∈B <;>
          simp [digit,unit,l,a.mp l,Slice.digits,ForestLine.coeff,ParityGrowth.sign,ParityDefect.single,ParityCode.pair,x,y] at nh ⊢
      simp [digit,unit,l,mt a.mpr l,Slice.digits]
    rw [ParityRoute.code,ParityRoute.code,e,ih (fun _ n=>m _ (List.mem_cons_of_mem i n))]

theorem root (v : Harvest.Present sc u s w) (q : Roots sc u s)
    (si : s.desk.s.g.role i=.plus) (prev : s.desk.s.prev (s.desk.s.g.block i)=none) :
    Enc sc (s.desk.s.g.h i-s.desk.s.origin)
      (cost u s.desk.shelf.B (selectedReal sc u s w (false,i))) := by
  obtain ⟨e,m,on,proof⟩:=v.base.shortRoot si prev
  have hit:=ParitySenderReal.occurs ((proof e m).mpr rfl)
  simp only [List.mem_singleton] at hit
  have price:=(q e m on).2 i (hit.imp Eq.symm Eq.symm)
  have src : ParityGrowth.source s.desk.shelf.B (i/2)=true := by
    obtain ⟨j,_,rfl⟩:=pair u v.even m
    have eq : i/2=j := by unfold ParityCode.pair at hit;omega
    rw [eq];exact on
  rw [PortEpoch.Physical.Sparse.direct_ok v si prev,cost,node src]
  exact price

#print axioms root
end WordRAM.FieldCPU.Pulse
