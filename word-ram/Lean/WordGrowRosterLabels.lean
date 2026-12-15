import WordGrowRosterAt
import WordReleaseAxis
import WordReleaseScratch
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open WordRAM.Native.Consult.Track.Flow.Fuse.Counter (Numbers count full)
open WordRAM.Native.Low32
open WordOrbit.Address (axes advance atOld)
open WordAudit.Pairs (Realized)
open WordAudit.Schur (parent)
open WordAudit.Schur.Layer (shape slots)
open Sweeper (Pass)
set_option maxHeartbeats 1650000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x y:Sheet F P} {δ:ParityPrice.Lex P}
  {k top N D b j r₀:Nat} {name:Nat→Nat} {tx:WordAudit.Tick F P}
  {ticket:Pocket F P} {X:RollCode.Tape F} {h:Mem b} {l:Labels}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "G₁" => x.line.desk.shelf
local notation "P₁" => parent x.pre.line x.book k

def oldLabels (x y:Sheet F P) (k:Nat) (name:Nat→Nat) (top:Nat):Labels:=
  ⟨top,x.line.desk.shelf.B.length,x.line.desk.shelf.N.length,x.book.cs.length,y.book.cs.length,
   (x.book.link k).1,(x.book.link k).2,name (x.book.link k).1,name (x.book.link k).2,
   parent x.pre.line x.book k,x.pre.stamp,
   decide (parent x.pre.line x.book k∈x.pre.line.desk.shelf.rows)⟩

def rows (D N:Nat) (name:Nat→Nat) (xs:List Nat):List Nat:=
  xs.map (fun i=>Pane.address D N (name i))

local notation "lab" => oldLabels x y k name top
local notation "out₀" => Labels.out lab D N (rows D N name (Shelf.B G₁))
  (rows D N name (Shelf.D G₁)) (rows D N name (Shelf.N G₁)) (rows D N name (Shelf.E G₁))
local notation "chosen" => WordOrbit.Address.advance x y name top

theorem rowMem (r:Realized sc u x k tx) (ok:Ready sc u x):
    DR∈axes x ∧ DC∈axes x:=by
  have p:=WordAudit.Schur.links ok.state.mounted.st (show k∈x.book.cs from r.sites.mem)
  exact ⟨List.mem_append_left _ p.1,List.mem_append_right _ p.2⟩

theorem fromSaved (r:Realized sc u x k tx) (ok:Ready sc u x)
    (nums:Numbers h x top) (saved:WordAudit.Schur.Scratch.Saved h x k P₁ j r₀)
    (fresh:get h .gram 5 0 9=y.book.cs.length)
    (alias₀:∀i∈axes x,get h .gram 27 13 i=name i)
    (parentSide:get h .gram 8 14 P₁=if P₁∈x.pre.line.desk.shelf.rows then 0 else 1):
    Source h lab:=by
  have t:=rowMem r ok
  refine ⟨nums.topAt,nums.basis,nums.reals,saved.count,fresh,saved.row,saved.col,alias₀ _ t.1,
    alias₀ _ t.2,saved.sender,saved.topAt,?_⟩
  simpa only [oldLabels,decide_eq_true_eq] using parentSide

theorem dropRow {xs:List Nat} (incl:xs⊆axes x) (r:k∈axes x)
    (model:WordOrbit.Address.Fits x name top):
    rows D N name (xs.filter (· != k))=
      (rows D N name xs).filter (· != Pane.address D N (name k)):=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    have mi:=incl (List.mem_cons_self ..)
    have t:=ih (fun _ h=>incl (List.mem_cons_of_mem _ h))
    unfold rows at *
    simp only [List.filter_cons,List.map_cons]
    by_cases a:i=k
    · subst i;simp [t]
    have e:Pane.address D N (name i)≠Pane.address D N (name k):=by
      intro h
      apply a
      exact model.inj i mi k r (by unfold Pane.address at h;omega)
    simp [e,a,t]

theorem onOld {xs:List Nat} (incl:xs⊆axes x):
    rows D N chosen xs=rows D N name xs:=by
  apply List.map_congr_left
  intro i h;rw [atOld name top y (incl h)]

theorem equation (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state x.pre.log δ x.pre.stamp (x.pre.stamp+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) (line:y.line=ticket.result.front)
    (bit:decide (x.book.cs.length=y.book.cs.length)=ticket.result.spent)
    (ok:Ready sc u x) (model:WordOrbit.Address.Fits x name top) (lo:top+2≤N):
    out₀=rows D N chosen (axes y):=by
  obtain ⟨b,n,d,e⟩:=WordAudit.Schur.Layer.shape r event old trail line
  have l:=rowMem r ok
  have bi:(G₁).B⊆axes x:=fun _ m=>List.mem_append_left _ (List.mem_append_left _ m)
  have di:(G₁).D⊆axes x:=fun _ m=>List.mem_append_left _ (List.mem_append_right _ m)
  have ni:(G₁).N⊆axes x:=fun _ m=>List.mem_append_right _ (List.mem_append_left _ m)
  have ei:(G₁).E⊆axes x:=fun _ m=>List.mem_append_right _ (List.mem_append_right _ m)
  have dr:(G₁).D.filter (· != DR)⊆axes x:=fun _ m=>di (List.mem_filter.mp m).1
  have dc:(G₁).E.filter (· != DC)⊆axes x:=fun _ m=>ei (List.mem_filter.mp m).1
  have app (xs ys:List Nat):rows D N chosen (xs++ys)=rows D N chosen xs++rows D N chosen ys:=
    List.map_append
  change _=rows D N chosen ((y.line.desk.shelf.B++y.line.desk.shelf.D)++
    (y.line.desk.shelf.N++y.line.desk.shelf.E))
  rw [b,n,d,e]
  simp only [app,onOld bi,onOld ni,onOld dr,onOld dc,dropRow di l.1 model,dropRow ei l.2 model]
  have on:Labels.hot lab↔ticket.result.spent=true:=by
    change x.book.cs.length=y.book.cs.length↔_
    rw [←bit,decide_eq_true_eq]
  by_cases active:ticket.result.spent=true
  · obtain ⟨rr,cc⟩:=WordAudit.Schur.Layer.slots r event old trail line active name top
    have pr:Pane.address D N top≠D+14*N:=by unfold Pane.address;omega
    have pc:Pane.address D N (top+1)≠D+14*N:=by unfold Pane.address;omega
    simp only [Labels.out,compose,Labels.newR,Labels.newC,ite_eq_left (on.mpr active),active,ite_true]
    simp only [oldLabels,choose,rows,List.map_cons,List.map_nil,rr,cc,
      List.append_assoc]
    simp only [pr,pc,ite_false]
  have no:¬Labels.hot lab:=fun h=>active (on.mp h)
  simp only [Labels.out,compose,Labels.newR,Labels.newC,ite_eq_right no,ite_eq_right active]
  simp only [oldLabels,choose,ite_true,rows,List.map_nil,List.append_assoc,List.nil_append]


theorem labels (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state x.pre.log δ x.pre.stamp (x.pre.stamp+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) (line:y.line=ticket.result.front)
    (bit:decide (x.book.cs.length=y.book.cs.length)=ticket.result.spent)
    (ok:Ready sc u x) (ready:Ready sc u y)
    (model:WordOrbit.Address.Fits x name top) (lo:top+2≤N) (tip:x.pre.stamp+1≤N)
    (nx:(axes x).length≤N) (ny:(axes y).length≤N)
    (current:∀j i,(axes x)[j]?=some i→X.ix (Pane.order D N j)=Pane.address D N (name i)):
    FitsN lab N ∧
    Intake X lab D N (rows D N name (G₁).B) (rows D N name (G₁).D)
      (rows D N name (G₁).N) (rows D N name (G₁).E) ∧
    out₀=rows D N chosen (axes y):=by
  have out:=equation (D:=D) r event old trail line bit ok model lo
  obtain ⟨l,h⟩:=rowMem r ok
  have ex:=Consult.Track.Flow.Fuse.Counter.full ok
  have ey:=Consult.Track.Flow.Fuse.Counter.full ready
  have a:=model.lt _ l
  have c:=model.lt _ h
  have fit:FitsN lab N:=by
    constructor <;> simp only [oldLabels] <;> omega
  have list:Fetch X.ix (D+15*N) (rows D N name (axes x)):=by
    intro j v f
    rw [rows,List.getElem?_map,Option.map_eq_some_iff] at f
    obtain ⟨i,hi,rfl⟩:=f
    exact current _ _ hi
  have good:D+14*N∉rows D N name (axes x):=by
    intro mem
    obtain ⟨i,m,q⟩:=List.mem_map.mp mem
    have sm:=model.lt _ m
    unfold Pane.address at q;omega
  have e:rows D N name (axes x)=rows D N name (G₁).B++rows D N name (G₁).D++
       rows D N name (G₁).N++rows D N name (G₁).E:=by
    simp only [axes,Shelf.axes,Shelf.rows,Shelf.cols,rows,List.map_append,List.append_assoc]
  rw [e] at list good
  have eq:=Consult.Track.Flow.Fuse.Counter.count ok
  refine ⟨fit,⟨list,good,?_,?_,?_,?_,?_⟩,out⟩
  · rw [rows,List.length_map];rfl
  · rw [rows,List.length_map];rfl
  · rw [rows,List.length_map];exact eq.1
  · rw [rows,List.length_map];exact eq.2
  rw [out,rows,List.length_map];exact ny

theorem listOut {Y:RollCode.Tape F} (p:Complete X Y lab D N out₀)
    (out:out₀=rows D N chosen (axes y)):
    ∀j i,(axes y)[j]?=some i→Y.ix (Pane.order D N j)=Pane.address D N (chosen i):=by
  intro j i h
  apply p.list
  rw [out,rows,List.getElem?_map,h]
  rfl

#print axioms fromSaved
#print axioms labels
#print axioms listOut
end WordAudit.Foreign.Weave.Roster
