import PortPackAim
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000

structure Taken (x y : Ctrl F P) (U N : Nat) : Prop where
  keep : ∀i,(i<11 ∨ 17<i)→y.index i=x.index i
  field : y.field=x.field
  vals : ∀i,(i<U ∨ U+2*N≤i)→y.value i=x.value i
  result : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

structure Debiting (x y : Ctrl F P) (N U D T k : Nat) (a : Alias) (L : List Nat)
    (rev : Bool) (i : Nat) : Prop extends Taken x y U N where
  source : y.index 16=D
  dest : y.index 13=ptr U i
  digit : y.index 14=T+N+i
  cursor : y.index 15=i
  copy : ∀j,j<i→PortDeadlineMerge.key y (ptr U j)=
    PortRefresh.scale rev (PortDeadlineMerge.key x (D+select a L j*k))

theorem payOneRun (sc : Scalars P) (u : Input F P) (width : k≤4)
    (dim : x.index 1=N) (sep : U+2*N≤D) (gap : 49≤T)
    (back : ∀j,j<N→x.index (T+N+j)=address N a L j) (bound : ∀i∈L,i<N)
    (hi : i<N) (r : Debiting x y N U D T k a L side i) :
    ∃z,Runs sc u (payOne side k) y z (7*N+17) ∧ Debiting x z N U D T k a L side (i+1) := by
  have size : y.index 1=N := (r.keep _ (by decide)).trans dim
  have e : y.index (y.index 14)=address N a L i := by
    rw [r.digit,r.keep _ (by omega),back _ hi]
  obtain ⟨m,q₁,f₁⟩:=locateRun sc u _ width size r.source e bound
  have dst := (f₁.same _ (by decide) (by decide) (by decide)).trans r.dest
  obtain ⟨v,q₂,f₂⟩:=twinRun sc u side f₁.ptr dst (by unfold ptr;omega)
  let z:=after sc v [.inc 14,.inc 15]
  have q₃ : Runs sc u finish v z 2 := straight sc u v _
  have p (j : Nat) (l : j<11 ∨ 17<j) : z.index j=x.index j := by
    unfold z;simp only [after,act,set_ne _ _ (show j≠14 by omega),set_ne _ _ (show j≠15 by omega)]
    rw [f₂.keep _ (by omega) (by omega),f₁.same _ (by omega) (by omega) (by omega),r.keep _ l]
  have val (j : Nat) (h : j<ptr U i ∨ ptr U i+2≤j) : z.value j=y.value j :=
    (f₂.vals _ h).trans (congrFun f₁.value j)
  refine ⟨z,(q₁.seq (q₂.seq q₃)).mono (by omega),
    ⟨⟨p,f₂.field.trans (f₁.field.trans r.field),
     fun j m=>(val _ (by unfold ptr;omega)).trans (r.vals _ m),
     f₂.res.trans (f₁.result.trans r.result)⟩,?_,?_,?_,?_,?_⟩⟩
  · change v.index 16=_
    rw [f₂.keep _ (by decide) (by decide),f₁.same _ (by decide) (by decide) (by decide),r.source]
  · change v.index 13=_
    rw [f₂.dst];unfold ptr;omega
  · change v.index 14+1=_
    rw [f₂.keep _ (by decide) (by decide),f₁.same _ (by decide) (by decide) (by decide),r.digit,Nat.add_assoc]
  · change v.index 15+1=_
    rw [f₂.keep _ (by decide) (by decide),f₁.same _ (by decide) (by decide) (by decide),r.cursor]
  intro j hj
  by_cases cur : j=i
  · subst j
    refine Eq.trans f₂.copy ?_
    unfold PortDeadlineMerge.key
    rw [f₁.value,r.vals _ (by omega),r.vals _ (by omega)]
  refine Eq.trans ?_ (r.copy j (by omega))
  unfold PortDeadlineMerge.key
  rw [val _ (by unfold ptr;omega),val _ (by unfold ptr;omega)]

theorem debitRun (sc : Scalars P) (u : Input F P) (rev : Bool) (width : k≤4)
    (dim : x.index 1=N) (sep : U+2*N≤D) (gap : 49≤T)
    (source : x.index 16=D) (dest : x.index 13=U) (digit : x.index 14=T+N)
    (cursor : x.index 15=0)
    (back : ∀j,j<N→x.index (T+N+j)=address N a L j) (bound : ∀i∈L,i<N) :
    ∃z,Runs sc u (debit rev k) x z (N*(7*N+19)+1) ∧ Debiting x z N U D T k a L rev N := by
  have size {y : Ctrl F P} {i : Nat} (p : Debiting x y N U D T k a L rev i) :
      y.index 1=N := (p.keep _ (by decide)).trans dim
  apply iterate (n:=N) (k:=7*N+17) (d:=.le 1 15) (body:=payOne rev k)
    (fun i y=>Debiting x y N U D T k a L rev i)
  · exact ⟨⟨fun _ _=>rfl,rfl,fun _ _=>rfl,rfl⟩,source,dest,digit,cursor,fun _ m=>False.elim (by omega)⟩
  · intro i hi y p
    exact ⟨by rw [test,size p,p.cursor];omega,payOneRun sc u width dim sep gap back bound hi p⟩
  intro y p
  rw [test,size p,p.cursor];omega

#print axioms debitRun
end PortGauge.Trim.Pack
