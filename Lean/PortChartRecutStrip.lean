import PortChartRecutErase
namespace PortStrips.Recede
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open PortChart.Replay (Untouched hop hopRun jumped)
open PeelArray (Block)
open ForestLine.Executable (Desk Shelf)
open PortRefresh (Plan)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:Table} {u:Input F P} {x y z:Ctrl F P} {sc:Scalars P}
  {r p q i j h l k n N R S T W :Nat} {xs ys zs:List Nat}
  {a b:Desk F P} {rr:PortRoster.Roster}

def Loss (j:Nat) (xs ys:List Nat):Prop:=
  ∃as bs i,xs=as++i::bs ∧ ys=as++bs ∧ (∀z∈as,z≠j ∧ z≠j+1) ∧ (i=j ∨ i=j+1)

structure Scar (n R k:Nat) (x y:Ctrl F P):Prop where
  keep:∀i,i<14∨20<i→i≠base n R+2*k→i<slab n R k ∨ slab n R (k+1)≤i→y.index i=x.index i
  field:y.field=x.field
  val:y.value=x.value
  res:y.result=x.result

theorem Scar.still (g:Scar n R k x y) (pos:0<n) (lt:k<4) :
    ∀i,i<14∨20<i→i<base n R∨output n R≤i→y.index i=x.index i:=by
  obtain ⟨l,h⟩:=slabBounds (R:=R) pos lt
  have ll:slab n R k≤slab n R (k+1):=by unfold slab;rw [Nat.mul_succ,Nat.add_assoc];omega
  exact fun i a b=>g.keep _ a (by omega) (by omega)

theorem Scar.last (p:Scar u.n R k x y) (pos:0<u.n) (lo:128≤R)
    (cur:k<4) (dst:l<4) :
    y.index (base u.n R+2*l+1)=x.index (base u.n R+2*l+1):=by
  obtain ⟨a,_⟩:=slabBounds (R:=R) pos cur
  have small:128≤base u.n R:=by unfold base;omega
  exact p.keep _ (by omega) (by omega) (.inl (by omega))

theorem Scar.other (p:Scar u.n R k x y) (pos:0<u.n) (lo:128≤R)
    (cur:k<4) (dst:l<4) (ne:l≠k) (b:Strip t u R l xs x) :
    Strip t u R l xs y := by
  obtain ⟨a,_⟩:=slabBounds (R:=R) pos cur
  have small:128≤base u.n R:=by unfold base;omega
  have L:=p.keep (base u.n R+2*l) (by omega) (by omega) (.inl (by omega))
  have H:=p.last pos lo cur dst
  refine ⟨by rw [L];exact b.low,by rw [H];exact b.high,by rw [L,H,b.size],?_⟩
  rw [L]
  apply b.block.copy
  rw [len]
  intro i l₀ h₀
  have beta:=b.low;have gamma:=b.high;have shape:=b.size
  obtain ⟨g,_⟩:=slabBounds (R:=R) pos dst
  apply p.keep i (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have le:slab u.n R (l+1)≤slab u.n R k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
    omega
  have le:slab u.n R (k+1)≤slab u.n R l :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ gt) _
  omega

theorem restoreRun (sc:Scalars P) (old:Strip t u R k xs x) (del:Loss j xs ys)
    (lo:128≤R) (pos:0<u.n) (lt:k<4)
    (addr:x.index 36=base u.n R) (first:x.index 12=j) (last:x.index 13=j+1) :
    ∃ y,Runs sc u (eraseOne k) x y (28*physical u.n+32) ∧ Scar u.n R k x y ∧
      Strip t u R k ys y := by
  obtain ⟨as,bs,i,rfl,rfl,pre,hit⟩:=del
  let T:=base u.n R
  let S:=x.index (T+2*k)
  have small:128≤T:=by unfold T base;omega
  have l:slab u.n R k≤S:=old.low
  have h:=old.high
  have q:x.index (T+2*k+1)=S+3*(as.length+bs.length+1):=by
    unfold S T
    rw [old.size,List.length_append,List.length_cons,Nat.add_assoc]
  obtain ⟨sl,_⟩:=slabBounds (R:=R) pos lt
  have step:slab u.n R (k+1)=slab u.n R k+3*physical u.n:=by
    unfold slab;rw [Nat.mul_succ];omega
  change T+8≤slab u.n R k at sl
  change x.index (T+2*k+1)≤slab u.n R (k+1) at h
  have data:Block x.index S (stream t u R as++stream t u R (i::bs)):=by
    simpa only [stream,List.flatMap_append] using old.block
  have shape:Block x.index S (stream t u R as++i::(PortRole.bank u.n R+i)::
      PortLaunch.Records.ptr (queueBase t u) i::stream t u R bs):=data
  obtain ⟨y,run,e⟩:=eraseRun sc k as addr (by change 48≤T;omega)
    (show x.index (base u.n R+2*k)=S from rfl) (by change T+2*k<S;omega) shape first last pre hit
  have keep:=e.keep (T+2*k+1) (by omega) (by change T+2*k+1≠T+2*k;omega)
    (by omega)
  refine ⟨_,run.mono (by omega),
    ⟨fun i a b c=>e.keep i a b (by omega),e.field,e.val,e.res⟩,
    ⟨by rw [e.head];omega,keep.symm ▸ h,?_,?_⟩⟩
  · change y.index (T+2*k+1)=_
    rw [keep,e.head,q,List.length_append];omega
  rw [e.head,stream,List.flatMap_append]
  have left:Block y.index (S+3) (stream t u R as):=pushBlock data.split.1 (by rw [len];exact e.copy)
  apply Block.join left
  have tail:Block x.index (S+(stream t u R as).length+3) (stream t u R bs):=
    shape.split.2.2.2.2
  rw [show S+3+(stream t u R as).length=S+(stream t u R as).length+3 by omega]
  apply tail.copy
  rw [len]
  intro v m _
  exact e.keep _ (by omega) (by change v≠T+2*k;omega) (by omega)

#print axioms Scar.still
#print axioms Scar.last
#print axioms Scar.other
#print axioms restoreRun
end PortStrips.Recede
