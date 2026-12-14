import PortEpochMerge
import PortEpochAliasStep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Both owner chains produce precisely the same logical visit words
even if several logical block numbers have already been recycled. -/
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


open PortOwnerView (View)
variable {d₀ : Desk F P} {ms ds : Nat→Option Nat}

open PortArm.Stack (Rise journey)
open PortChart.Exit (Books)
theorem ascendVia (v : a.LiveState sc) (view : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (rise : Rise a.s N i L) (si : a.s.g.role i=.plus) (pos : x.index 20=slot T i)
    (lo : p≤x.index 23) (room : x.index 23+(L.reverse.flatMap (visit sc u a)).length≤p+N) :
    ∃ y, Runs sc u ascend x y (L.length*(46*N+34)+1) ∧
      Print x y (L.reverse.flatMap (visit sc u a)) 11 35 := by
  induction rise generalizing x with
  | @root i small eq =>
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil] at room ⊢
    obtain ⟨y,r,m,d⟩:=passVia v view h pos si lo room
    have low:=h.low;have top:=h.space
    have on : ¬test x (.le 20 10):=by rw [test,pos,slot,h.zero];omega
    have off : test y (.le 20 10):=by rw [test,d,eq,pointer];omega
    exact ⟨_,(Runs.again on r (Runs.stop sc u off _)).mono (by omega),m⟩
  | @next i j xs small eq _ ih =>
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.flatMap_cons,
      List.length_append,List.length_cons,List.length_nil,Nat.add_mul,Nat.zero_mul,Nat.one_mul] at room ⊢
    obtain ⟨y,r,m,d⟩:=passVia v view h pos si lo (by omega)
    have low:=h.low;have top:=h.space
    have on : ¬test x (.le 20 10):=by rw [test,pos,slot,h.zero];omega
    rw [eq,pointer] at d
    have e:=m.endAt
    obtain ⟨z,t,b⟩:=ih (h.copy m lo (by omega)) (v.book.parent _ _ si eq).1 d
      (by omega) (by omega)
    exact ⟨_,(Runs.again on r t).mono (by omega),m.join b (by omega)⟩

theorem trackVia (v : a.LiveState sc) (view : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (input : Nat) (reg : input=106 ∨ input=107) (atIx : x.index input=i)
    (si : a.s.g.role i=.plus) (lo : p≤x.index 23)
    (room : x.index 23+(armWord sc u a i).length≤p+N) :
    ∃ y, Runs sc u (track input) x y (N*(46*N+34)+5*N+4) ∧
      Print x y (armWord sc u a i) 11 35 := by
  let w:=after sc x [.mov 20 42]
  obtain ⟨y,r,e,b,f,m,g⟩:=shift sc u w 20 input 2 (by omega) (by decide) (by omega)
  have n : w.index input=i := (set_ne x (d:=20) _ (by omega)).trans atIx
  have same : Print x y [] 11 35 := by
    refine Print.empty ⟨b,f,fun _ _=>congrFun e _⟩ ?_
    intro j work
    rw [g _ (by omega) (by omega)]
    exact set_ne _ _ (by omega)
  have pos : y.index 20=slot T i := by
    rw [m,n]; change x.index 42+i*2=_
    rw [h.pointer,slot];omega
  have len : y.index 23=x.index 23 := same.endAt
  have low:=h.low;have top:=h.space
  have syl := journey v (boundVia view h) si
  obtain ⟨z,t,d⟩:=ascendVia v view (h.copy same lo (by omega)) syl.rise si pos (by omega)
    (by rw [len];exact room)
  refine ⟨_,((straight sc u x [.mov 20 42]).seq (r.seq t)).mono ?_,same.join d (by omega)⟩
  have count:=Nat.mul_le_mul_right (46*N+34) syl.size
  have bound:=boundVia view h _ (v.live si)
  rw [n]
  change 1+(i*(2+3)+2+(_*(46*N+34)+1))≤_
  omega

variable {h : Harvest F P}
theorem armsVia (a : h.Contact sc u) (view : View h.front.desk d₀ ms ds) (z : Panel u d₀ x N T p)
    (left : x.index 106=h.v) (right : x.index 107=h.z) (beg : x.index 23=p)
    (room : (hot sc u h).length≤N) :
    ∃ y, Runs sc u arms x y (2*(N*(46*N+34)+5*N+4)) ∧ Print x y (hot sc u h) 11 35 := by
  have v:=a.phase.base.armed.ready.live
  have root:=(v.found a.collision).1
  rw [hot,List.length_append] at room
  obtain ⟨y,r,m⟩:=trackVia v view z 106 (.inl rfl) left root.2.1 (by omega) (by omega)
  have size:=z.low;have top:=z.space;have hi:=m.endAt
  obtain ⟨w,t,d⟩:=trackVia v view (z.copy m (by omega) (by omega)) 107 (.inr rfl)
    ((m.keepLow (by omega) 107 (by decide) (by decide)).trans right) root.2.2 (by omega) (by omega)
  exact ⟨_,(r.seq t).mono (by omega),m.join d (by omega)⟩


structure PortXGate (u : Input F P) (h : Harvest F P) (d₀ : Desk F P) (x : Ctrl F P) (N T p : Nat) : Prop
    extends Panel u d₀ x N T p where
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


theorem readerVia (a : h.Contact sc u) (view : View h.front.desk d₀ ms ds) (g : PortXGate u h d₀ x N T p) (o : Outline sc u h N) :
    ∃ y, Runs sc u reader x y (240*(N*N)) ∧ Written x y p N (output sc u h) := by
  have lim:=o.limit
  have lo:=g.low
  obtain ⟨v,r,m⟩:=armsVia a view g.toPanel g.left g.right g.beginAt (by omega)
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


#print axioms armsVia
#print axioms readerVia
end PortEpoch.Physical.Reader
