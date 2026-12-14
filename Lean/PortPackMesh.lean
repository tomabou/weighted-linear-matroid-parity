import PortPackGather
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

def routesTo (M : Nat) (a : Alias) (L : List Nat) (i : Nat) :=
  if a.get i∈L then M+a.get i else 40

def Routed (x : Ctrl F P) (U M N : Nat) (a : Alias) (L : List Nat) :=
  ∀i,i<N→x.index (U+i)=routesTo M a L i

structure Mesh (x y : Ctrl F P) (M R N : Nat) (f : Nat→Bool) : Prop extends Quiet x y where
  keep : ∀i,(i<37 ∨ 44<i)→(i<M ∨ M+N≤i)→(i<R ∨ R+N≤i)→y.index i=x.index i
  bits : ∀i,i<N→y.index (R+i)=(f i).toNat

def mesh := block [.mov 37 25,.mov 38 30,.lit 39 0] ;;ₚ Deck.copy ;;ₚ
  block [.mov 37 29,.mov 38 25,.lit 39 0,.lit 40 0] ;;ₚ gather

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem meshRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (mask : x.index 25=R) (mode : x.index 28=0)
    (ind : x.index 29=U) (scratch : x.index 30=M)
    (low : 49≤U) (sep : U+N≤M) (gap : M+N≤R)
    (data : ∀i,i<N→x.index (R+i)=(f i).toNat)
    (map₀ : Routed x U M N a L) (inside : ∀i∈L,i<N)
    (off : ∀i,f i=true→i∈L) :
    ∃y,Runs sc u mesh x y (19*N+9) ∧ Mesh x y M R N (fun i=>f (a.get i)) := by
  let z:=after sc x [.mov 37 25,.mov 38 30,.lit 39 0]
  have r : Runs sc u (block [.mov 37 25,.mov 38 30,.lit 39 0]) x z 3 := straight sc u x _
  have z₀ (i : Nat) (free : i<37 ∨ 44<i) : z.index i=x.index i := by
    unfold z;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  have pre : Deck.Source M N R f false z :=
    ⟨by omega,gap,dim,mode,mask,scratch,rfl,fun _ h=>(z₀ _ (by omega)).trans (data _ h)⟩
  obtain ⟨m,copy,c⟩:=Deck.copyRun sc u pre
  let v:=after sc m [.mov 37 29,.mov 38 25,.lit 39 0,.lit 40 0]
  have l : Runs sc u (block [.mov 37 29,.mov 38 25,.lit 39 0,.lit 40 0]) m v 4 := straight sc u m _
  have v₀ (i : Nat) (free : i<37 ∨ 44<i) : v.index i=m.index i := by
    unfold v;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  have keep (i : Nat) (d : i<37 ∨ 44<i) (mid : i<M ∨ M+N≤i) : v.index i=x.index i :=
    (v₀ i d).trans ((c.patch.keep _ d mid).trans (z₀ i d))
  have path₀ (i : Nat) (hi : i<N) : v.index (U+i)=routesTo M a L i :=
    (keep _ (by omega) (by omega)).trans (map₀ i hi)
  have ready : Gather v U R N (fun i=>f (a.get i)) := by
    refine ⟨low,by omega,(keep _ (by omega) (by omega)).trans dim,
      show m.index 29=U from (c.patch.keep _ (by omega) (by omega)).trans ind,
      show m.index 25=R from (c.patch.keep _ (by omega) (by omega)).trans mask,rfl,?_,?_⟩
    · intro i hi
      rw [path₀ i hi,routesTo]
      split
      · next e => have := inside _ e;omega
      omega
    intro i hi
    rw [path₀ i hi,routesTo]
    split
    · next e => exact (v₀ _ (by omega)).trans (c.data _ (inside _ e))
    next miss =>
      have zero : f (a.get i)=false := Bool.eq_false_iff.mpr (fun e=>miss (off _ e))
      rw [zero];rfl
  obtain ⟨y,g,b⟩:=gatherRun sc u ready
  refine ⟨y,(r.seq (copy.seq (l.seq g))).mono (by omega),
    ⟨⟨b.patch.mem.trans c.patch.mem,b.patch.value.trans c.patch.value,
      b.patch.result.trans c.patch.result⟩,?_,b.data⟩⟩
  exact fun _ d mid out=>(b.patch.keep _ d out).trans (keep _ d mid)

#print axioms meshRun
end PortGauge.Trim.Pack
