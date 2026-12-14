import PortEpochOutline
/-! Complete sparse read: contact, live directory, actual price bank and
current card registry. No physical archive of prior words is required. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

variable {h : Harvest F P}
structure Gate (u : Input F P) (h : Harvest F P) (x : Ctrl F P) (N T p : Nat) : Prop
    extends Panel u h.front.desk x N T p where
  left : x.index 106=h.v
  right : x.index 107=h.z
  count0 : x.index 22=0
  beginAt : x.index 23=p
  dim : x.index 40=N
  aux : x.index 47=p+N
  top : x.index 48=p+N+N
  cards : Cards x N (p+N) h.ledger h.ledger.cs.reverse
  stop : x.index 46=x.index 35+4*h.ledger.cs.reverse.length
  num : h.ledger.cs.length≤N

structure Kept (x y : Ctrl F P) (p N : Nat) : Prop extends Same x y where
  same : ∀ i,i<10 ∨ 49≤i → i<p ∨ p+2*N≤i → y.index i=x.index i

structure Written (x y : Ctrl F P) (p N : Nat) (L : List Nat) : Prop extends Kept x y p N where
  data : Block y.index p L
  len : y.index 22=L.length

def reader := arms ;;ₚ stencil ;;ₚ catalog

theorem clock (pos : 0<N) (l : i≤N) (k : j≤N) :
    2*(N*(46*N+34)+5*N+4)+(N*(7*i+8)+3+(j*(11*N+24)+1))≤240*(N*N) := by
  apply Nat.le_trans (m:=2*(N*(46*N+34)+5*N+4)+(N*(7*N+8)+3+(N*(11*N+24)+1)))
  · have e:=Nat.mul_le_mul_left N (show 7*i+8≤7*N+8 by omega)
    have f:=Nat.mul_le_mul_right (11*N+24) k
    omega
  have e:=Nat.le_mul_of_pos_left N pos
  have line (b c : Nat) : N*(b*N+c)=b*(N*N)+N*c:=by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm N b,Nat.mul_assoc]
  rw [line 46 34,line 7 8,line 11 24]
  omega

theorem readerRun (a : h.Contact sc u) (g : Gate u h x N T p) (o : Outline sc u h N) :
    ∃ y, Runs sc u reader x y (240*(N*N)) ∧ Written x y p N (output sc u h) := by
  have lim:=o.limit
  have lo:=g.low
  obtain ⟨v,r,m⟩:=armsRun a g.toPanel g.left g.right g.beginAt (by omega)
  have data : Block v.index p (hot sc u h):=by rw [←g.beginAt];exact m.put
  have base:=g.beginAt
  have small:=m.keepLow (by omega)
  have endV:=m.endAt
  obtain ⟨w,t,b⟩:=stencilRun sc u data lo (N:=N) (by omega)
    ((small 41 (by decide) (by decide)).trans g.price)
    (by omega) ((small 40 (by decide) (by decide)).trans g.dim)
    ((small 47 (by decide) (by decide)).trans g.aux)
  have fixed (j : Nat) (reg : 35≤j) (lt : j<128) : w.index j=x.index j :=
    (b.low lo j (by omega) lt).trans (small _ (by omega) lt)
  have high (j : Nat) (e : p+N+N≤j) : w.index j=x.index j :=
    (b.same _ (by omega) (by omega)).trans (m.table _ (by omega) (by omega) (.inr (by omega)))
  have panel : Table w N (p+N) (hot sc u h) :=
    ⟨by omega,(fixed _ (by decide) (by decide)).trans g.aux,
      (fixed _ (by decide) (by decide)).trans g.top,
      (b.low lo 10 (by decide) (by decide)).trans ((small _ (by decide) (by decide)).trans g.zero),
      b.bits,o.support⟩
  have d : Cards w N (p+N) h.ledger h.ledger.cs.reverse:=by
    intro i hi
    rw [fixed _ (by decide) (by decide)]
    exact (g.cards i hi).copy high
  have eW : w.index 23=p+(hot sc u h).length:=by rw [b.low lo 23 (by decide) (by decide),endV,base]
  have nW : w.index 22=(hot sc u h).length:=by rw [b.low lo 22 (by decide) (by decide),m.len,g.count0,Nat.zero_add]
  obtain ⟨y,s,k⟩:=catalogRun sc u panel d (by omega) (by omega)
    (by rw [fixed _ (by decide) (by decide),fixed 35 (by decide) (by decide),g.stop])
  have endY:=k.endAt
  have full : Same x y:=m.toSame.trans
    ((show Same v w from ⟨b.field,b.res,fun _ _=>congrFun b.vals _⟩).trans k.toSame)
  refine ⟨_,(r.seq (t.seq s)).mono (clock g.positive (by omega)
      (by rw [List.length_reverse];exact g.num)),⟨⟨full,?_⟩,?_,?_⟩⟩
  · intro i e q
    exact (k.keep _ (by omega) (by omega) (by omega) (by omega)).trans
      ((b.same _ (by omega) (by omega)).trans
      (m.keep _ (by omega) (by omega) (by omega) (by omega)))
  · apply PeelArray.Block.join
    · exact data.copy (fun i l t=>
        (k.table _ (by omega) (by omega) (.inl (by omega))).trans (b.same _ (by omega) (by omega)))
    rw [←eW]
    exact k.put
  · rw [k.len,nW,output,List.length_append]

#print axioms readerRun

end PortEpoch.Physical.Reader

