import PortEpochCursor
import PortOwnerAwake
import PortEpochMerge
import PortEpochMaterial
import PortEpochOffer
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader.Dawn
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


open PortOwnerView (AwakeView)
variable {d₀ : Desk F P} {ms ds : Nat→Option Nat}

theorem boundVia (w : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p) :
    ∀ i∈a.shelf.axes,i<N := by rw [←w.shelf]; exact h.bound

theorem markedVia (sc : Scalars P) (w : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : i∈a.shelf.axes) (on : a.s.g.role i=.plus) (se : a.s.entry i∈a.shelf.axes) :
    ∃ y, Runs sc u marked x y (46*N+16) ∧ Print x y (labels sc (grand u) (amount a i)) 11 35 ∧
      y.index 26=x.index 26 := by
  have g : d₀.s.entry i=a.s.entry i := w.gate i si on
  have eq : amount d₀ i=amount a i := by simp only [amount,g,w.height]
  rw [←eq]
  exact markedRun sc h lo sender (gate.trans g.symm) (by rw [w.shelf];exact si)
    (by rw [w.shelf,g];exact se)

theorem regularVia (v : a.LiveState sc) (view : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : a.s.prev (a.s.g.block i)=some r) :
    ∃ y, Runs sc u regular x y (46*N+20) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  have m := markedVia sc view h lo sender gate (v.live si) si (v.bound _ (v.book.entrance si prev).1)
  have l : test x (.le 44 21) ↔ 2*grand u≤i:=by
    rw [test,h.twice,sender]
  have r : test x (.le 44 24) ↔ 2*grand u≤a.s.entry i:=by
    rw [test,h.twice,gate]
  simp only [visit,prev,reduceCtorEq,↓reduceIte,Bool.and_eq_true,raw_iff h.even]
  by_cases no : 2*grand u≤i
  · rw [if_neg (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.yes (l.mpr no) w _).mono (by omega),d,b⟩
  have first : ¬test x (.le 44 21):=fun e=>no (l.mp e)
  by_cases no' : 2*grand u≤a.s.entry i
  · rw [if_neg (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.no first (Runs.yes (r.mpr no') w _) _).mono (by omega),d,b⟩
  rw [if_pos (by omega)]
  have next : ¬test x (.le 44 24):=fun e=>no' (r.mp e)
  obtain ⟨z,w,d,_⟩:=sendRun sc u 24 21 lo (by decide) (by decide) (by decide)
  rw [sender,gate] at d
  exact ⟨_,(Runs.no first (Runs.no next w _) _).mono (by omega),d.plain,
    d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩

theorem emitVia (v : a.LiveState sc) (view : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : x.index 26=pointer T (a.s.prev (a.s.g.block i))) :
    ∃ y, Runs sc u emit x y (46*N+22) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  cases eq : a.s.prev (a.s.g.block i) with
  | none =>
    have e : test x (.le 26 10):=by rw [test,prev,eq,pointer,h.zero];omega
    obtain ⟨y,w,d,_⟩:=pushRun sc u 21 lo
    rw [sender] at d
    simp only [visit,eq,↓reduceIte]
    exact ⟨_,(Runs.yes e w _).mono (by omega),d.plain,
      d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩
  | some j =>
    have b:=h.low;have f:=h.space
    have e : ¬test x (.le 26 10):=by rw [test,prev,eq,pointer,slot,h.zero];omega
    obtain ⟨y,w,d,r⟩:=regularVia v view h lo sender gate si eq
    exact ⟨_,(Runs.no e w _).mono (by omega),d,r⟩

theorem passVia (v : a.LiveState sc) (view : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
    (pos : x.index 20=slot T i) (si : a.s.g.role i=.plus) (lo : p≤x.index 23)
    (room : x.index 23+(visit sc u a i).length≤p+N) :
    ∃ y, Runs sc u pass x y (46*N+32) ∧ Print x y (visit sc u a i) 11 35 ∧
    y.index 20=pointer T (a.s.prev (a.s.g.block i)) := by
  have l:=Nat.le_trans h.low lo
  obtain ⟨z,s,e,c,k,b⟩:=loadRun sc h pos (boundVia view h _ (v.live si)) l
  have g : d₀.s.entry i=a.s.entry i := view.gate i (v.live si) si
  rw [g] at k
  rw [view.prev i (v.live si) si] at b
  have top:=h.space
  obtain ⟨w,r,d,prev⟩:=emitVia v view (h.copy e lo (by rw [e.endAt];simp;omega)) (e.step l) c k si b
  have f:=localsOnly sc w [.mov 20 26] (A:=11) (B:=35) (by decide)
  have o : Print x w (visit sc u a i) 11 35 :=e.join d l
  refine ⟨_,(s.seq (r.seq (straight sc u _ [.mov 20 26]))).mono ?_,?_,prev.trans b⟩
  · change 9+(46*N+22+1)≤_;omega
  · simpa only [List.append_nil] using o.join f l


#print axioms passVia
end PortEpoch.Physical.Reader.Dawn

namespace PortEpoch.Physical.Reader.Dawn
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


open PortOwnerView (AwakeView)
variable {d₀ : Desk F P} {ms ds : Nat→Option Nat}

open PortArm.Stack (Rise journey)
open PortChart.Exit (Books)
theorem ascendVia (v : a.LiveState sc) (view : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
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

theorem trackVia (v : a.LiveState sc) (view : AwakeView a d₀ ms ds) (h : Panel u d₀ x N T p)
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
theorem armsVia (a : h.Contact sc u) (view : AwakeView h.front.desk d₀ ms ds) (z : Panel u d₀ x N T p)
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


theorem readerVia (a : h.Contact sc u) (view : AwakeView h.front.desk d₀ ms ds) (g : PortXGate u h d₀ x N T p) (o : Outline sc u h N) :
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
end PortEpoch.Physical.Reader.Dawn

namespace PortEpoch.Physical.Reader.Dawn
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

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (AwakeView)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

structure AcceptX (t : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) (d₀ : Desk F P) (ds : Nat→Option Nat) : Prop where
  contact : h.Contact sc u
  busy : h.Busy u
  archive : ∃ storage : Nat→Nat→List Nat,Library u h.front h.ledger routes storage ∧
    h.diary=signedNotes h.front.desk h.front.mark (indexWords h.front h.ledger storage)
  view : AwakeView h.front.desk d₀ h.front.mark ds
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr h.ledger d₀ ds f past
  hooks : PortSeat.Hooks x u.n R h.ledger routes
  loc : PortSeat.Locator x u.n R
  win : (x.index 106,x.index 107)=(h.v,h.z)

structure MadeX (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (rr : Roster)
    (routes : Nat→List Nat) (f past : Nat→Nat) (d₀ : Desk F P) (ds : Nat→Option Nat) : Prop where
  view : AwakeView h.front.desk d₀ h.front.mark ds
  ready : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s rr h.ledger d₀ ds f past
  hooks : PortSeat.Hooks y u.n R h.ledger routes
  loc : PortSeat.Locator y u.n R
  old : y.index (control t u.n+15)=R+282*physical u.n
  ptr : y.index (control t u.n+16)=PortStrips.base u.n R
  selected : ∃ L,L.Perm h.walk ∧ Block y.index (queueBase t u) L ∧ y.index 22=L.length
  frame : Frame t u x y



theorem gateVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) (e : Clean x y)
    (s0 : Live t u R (vault u.n R) h.ledger.cs.length y) :
    PortXGate u h d₀ y (physical u.n) (mark u.n R) (queueBase t u) := by
  have v:=h₀.ready.plan
  have a:=h₀.ready.bank
  obtain ⟨pos,fit,lo,le⟩:=extentBound v.space v.arena
  have age:=a.space.upper
  have top : queueBase t u+physical u.n≤mark u.n R:=by unfold mark;omega
  have press : 128≤mark u.n R:=by omega
  constructor
  · refine ⟨v.space.even,pos,fit,top,lo,s0.zero,s0.price,s0.marks,s0.cnt,s0.twice,
      v.dir.copy (fun j h _=>e.same _ (by omega)),v.bound,?_⟩
    intro i m
    rw [e.vals]
    exact congrArg Lex.aux (v.prices i m)
  · exact (e.same 106 (by decide)).trans (congrArg Prod.fst h₀.win)
  · exact (e.same 107 (by decide)).trans (congrArg Prod.snd h₀.win)
  · exact s0.count0
  · exact s0.first
  · exact s0.dim
  · exact s0.mask
  · exact s0.finish
  · intro i hi
    let k:=h.ledger.cs.reverse[i]
    have m : k∈h.ledger.cs:=List.mem_reverse.mp (List.getElem_mem _)
    obtain ⟨b,_,c,_⟩:=a.interval m
    have d:=a.data k m
    have ptr:=a.address i hi
    rw [s0.cards]
    refine ⟨by omega,_,_,by exact Nat.le_trans (by omega) b,by exact Nat.le_trans (by omega) c,?_,
      (e.same _ (by omega)).trans d.first,(e.same _ (by omega)).trans d.second,
      (e.same _ (by omega)).trans d.mask,fun j l=>(e.same _ (by omega)).trans (d.bits j l)⟩
    exact (e.same _ (by omega)).trans ptr.price
  · rw [s0.endAt,s0.cards,List.length_reverse]
  · exact a.short

theorem selectVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) :
    ∃ y, Runs sc u (select t) x y (1200*(physical u.n*physical u.n)) ∧
      Written x y (queueBase t u) (physical u.n) (output sc u h) ∧
      (output sc u h).Perm h.walk := by
  have v:=h₀.ready.plan
  obtain ⟨p,_,_,_⟩:=extentBound v.space v.arena
  obtain ⟨z,r,c,d⟩:=locateRun sc v.space v.arena v.size h₀.ready.reg
  have gate:=gateVia h₀ c d
  obtain ⟨storage,lib,writable⟩:=h₀.archive
  have o:=derive h₀.contact h₀.busy lib writable (by rw [←h₀.view.shelf];exact v.bound)
  obtain ⟨y,s,q⟩:=readerVia h₀.contact h₀.view gate o
  refine ⟨_,(r.seq s).mono ?_,⟨⟨?_,?_⟩,q.data,q.len⟩,o.order⟩
  · have m:=Nat.le_mul_of_pos_left (physical u.n) p
    omega
  · exact (show Same x z from ⟨c.field,c.res,fun _ _=>congrFun c.vals _⟩).trans q.toSame
  exact fun j m b=>(q.same j m b).trans (c.same _ m)


theorem runVia (h₀ : AcceptX t sc u R x h s rr routes f past d₀ ds) :
    ∃ y, Runs sc u (readWalk t) x y (3000*(physical u.n*physical u.n)) ∧
      MadeX t u R x y h s rr routes f past d₀ ds := by
  have a:=h₀.ready.plan
  have d:=zone a
  obtain ⟨v,r,m⟩:=PortShadow.stampRun sc a.space a.arena a.size
  have k : Frame t u x v :=
    ⟨⟨m.field,m.res,fun i _=>congrFun m.val i⟩,fun i b _ e g=>m.index _ (by omega) e g⟩
  have next : AcceptX t sc u R v h s rr routes f past d₀ ds :=
    ⟨h₀.contact,h₀.busy,h₀.archive,h₀.view,k.ready h₀.ready,k.hooks d h₀.hooks,k.loc d h₀.loc,
      (k.win d).trans h₀.win⟩
  obtain ⟨y,t₁,w,order⟩:=selectVia next
  have c : Frame t u x y :=
    ⟨k.toSame.trans w.toSame,fun i a b p q=>(w.same i a b).trans (k.same i a b p q)⟩
  have l:=d.large;have e:=d.roster;have p:=d.pool;have hi:=d.page
  refine ⟨_,(r.seq t₁).mono ?_,h₀.view,c.ready h₀.ready,c.hooks d h₀.hooks,c.loc d h₀.loc,
    (w.same _ (by omega) (by omega)).trans m.old,
    (w.same _ (by omega) (by omega)).trans m.order,
    ⟨_,order,w.data,w.len⟩,c⟩
  have n:=(extentBound a.space a.arena).1
  have big:=Nat.le_mul_of_pos_left (physical u.n) n
  omega


#print axioms runVia
end PortEpoch.Physical.Reader.Dawn

namespace PortEpoch.Physical.Reader.Dawn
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

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (AwakeView)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage tag)
open PortStrips (Board)
open PortShadow (Signed)
open PortChart.Exit.Reopen (bud)

theorem boardVia (view : AwakeView h.front.desk d₀ h.front.mark ds)
    (b : Board t u R d₀ x) : Board t u R h.front.desk x := by
  refine ⟨b.pos,?_,?_,?_,?_,b.rows,b.cols⟩
  · rw [←view.shelf]; exact b.B
  · rw [←view.shelf]; exact b.D
  · rw [←view.shelf]; exact b.N
  · rw [←view.shelf]; exact b.E

theorem stageVia (a : h.Contact sc u) (view : AwakeView h.front.desk d₀ h.front.mark ds)
    (st : Stage x n R V h.ledger d₀ ds f past) :
    Stage x n R V h.ledger h.front.desk h.front.mark f past := by
  refine ⟨st.toHome,st.space,?_,?_,st.control,⟨st.pointer.low,?_⟩⟩
  · have := st.words
    unfold PortRole.Words at *
    rw [view.shelf,view.roles] at this
    exact this
  · rw [←view.shelf];exact st.bounded
  · intro i hi
    have mem : h.ledger.cs.reverse[i]∈h.ledger.cs := List.mem_reverse.mp (List.getElem_mem _)
    have first := (a.phase.base.escrow.toNetwork.axes mem).1
    rw [st.pointer.flagged i hi]
    unfold PortGauge.Trim.Yard.Files.tag
    rw [view.tags _ first]

theorem cashVia (sc : Scalars P) (view : AwakeView h.front.desk d₀ h.front.mark ds)
    (p : Plan t u R x rr d₀) (wide : 128≤header t)
    (old : Signed u.n R x d₀ h.ledger) :
    ∃y,Runs sc u (PortShadow.cash t) x y (486*physical u.n+88) ∧
      PortShadow.Only x y (PortShadow.base u.n R) (physical u.n) ∧
      ∀i∈h.board.beforeRows++h.board.beforeCols,
        PortGauge.Cache.raw y (PortShadow.base u.n R) i=
          ParityPivotDual.col h.board.beforeRows h.board.a i := by
  obtain ⟨y,j,m,col⟩ := PortShadow.cashRun sc p wide old
  rw [view.shelf] at col
  have e:=PortTwin.axes h
  refine ⟨y,j,m,?_⟩
  intro i im
  have mem := (e.1.append e.2).mem_iff.mpr im
  rw [col i mem]
  simp only [ParityPivotDual.col,e.1.mem_iff];rfl

#print axioms boardVia
#print axioms stageVia
#print axioms cashVia
end PortEpoch.Physical.Reader.Dawn

namespace PortEpoch.Physical.Reader.Dawn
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

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (AwakeView)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

theorem MadeX.upper (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t) :
    128≤R ∧ control t u.n+17≤PortStrips.base u.n R := by
  have low:=(p.ready.plan.geo wide).2.2.2
  have a:=PortScanArena.order t u
  have b:=p.ready.plan.arena.above
  have c:=p.ready.bank.space.nonzero
  have d : archive t u.n=header t+8+12*physical u.n+2 := rfl
  unfold PortStrips.base
  rw [controlEq]
  omega

theorem MadeX.band (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (i : Nat) (hi : PortStrips.base u.n R≤i) : y.index i=x.index i := by
  obtain ⟨low,above⟩:=p.upper wide
  have b := p.ready.plan.geo wide
  unfold PortStrips.base at hi above
  exact p.frame.same _ (by omega) (by omega) (by omega) (by omega)

theorem MadeX.board (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (old : Board t u R h.front.desk x) : Board t u R h.front.desk y :=
  old.copy (fun _ l _=>p.band wide _ l)

theorem MadeX.staged (p : MadeX t u R x y h s rr routes f past d₀ ds) (wide : 128≤header t)
    (d : Stage x u.n R (vault u.n R) h.ledger d₀ ds f past) :
    Stage y u.n R (vault u.n R) h.ledger d₀ ds f past := by
  have upper := d.space.upper
  have lo := d.space.nonzero
  have bounded := PortRoster.bounds t u
  have hi : 128≤control t u.n := by rw [controlEq];omega
  have low (i) (l : 83≤i) (e : i≤90) : y.index i=x.index i :=
    p.frame.same _ (by omega) (by omega) (by omega) (by omega)
  have high (i) (l : vault u.n R≤i) : y.index i=x.index i :=
    p.band wide _ (by unfold PortStrips.base;omega)
  refine ⟨p.ready.bank.toHome,d.space,p.ready.plan.words,p.ready.plan.bound,?_,?_⟩
  · have b:=d.control
    exact ⟨(low _ (by decide) (by decide)).trans b.dst,(low _ (by decide) (by decide)).trans b.last,
      (low _ (by decide) (by decide)).trans b.null,(low _ (by decide) (by decide)).trans b.read,
      (low _ (by decide) (by decide)).trans b.write,(low _ (by decide) (by decide)).trans b.stop,
      (low _ (by decide) (by decide)).trans b.rst,(low _ (by decide) (by decide)).trans b.endAt,
      (p.band wide _ (by unfold PortStrips.base zeroCell;omega)).trans b.clear⟩
  constructor
  · intro i e
    rw [high _ (by unfold links;omega)]
    exact d.pointer.low i e
  intro i e
  rw [high (_+1) (by unfold links;omega),high _ (d.pointer.low i e)]
  exact d.pointer.flagged i e


theorem AcceptX.reflect (p : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (e : Only x y (base u.n R) (physical u.n)) :
    AcceptX t sc u R y h s rr routes f past d₀ ds := by
  have top:=p.ready.bank.space.upper
  have lo:=p.ready.bank.space.nonzero
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>p.ready.plan.bound _ (by rw [p.view.shelf]; exact PortGrowth.donor p.contact.phase.base.escrow.layout (i:=k) m)
  refine ⟨p.contact,p.busy,p.archive,p.view,reflectBank e p.ready,?_,?_,?_⟩
  · apply p.hooks.move bound
    · intro i a _;exact e.ix _ (by unfold PortSeat.handle at a;omega)
    intro i a _;exact e.ix _ (by unfold PortSeat.depot at a;omega)
  · exact p.loc.transport (fun i a _=>e.ix _ (by unfold PortSeat.table at a;omega))
  rw [e.ix _ (by decide),e.ix _ (by decide),p.win]

theorem AcceptX.rearm (a : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (q : Preserved x y R (vault u.n R) (physical u.n) h.ledger.cs.length)
    (ready : Valid t u R y s rr h.ledger d₀ ds f past) :
    AcceptX t sc u R y h s rr routes f past d₀ ds := by
  have sp := a.ready.bank.space
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>a.ready.plan.bound _ (by rw [a.view.shelf]; exact PortGrowth.donor a.contact.phase.base.escrow.layout (i:=k) m)
  have keep:=q.before sp.upper sp.nonzero
  refine ⟨a.contact,a.busy,a.archive,a.view,ready,q.hooks sp a.hooks bound,q.locator sp a.loc,?_⟩
  have := sp.nonzero
  rw [keep 106 (by decide) (by omega),keep 107 (by decide) (by omega),a.win]



#print axioms MadeX.staged
#print axioms AcceptX.reflect
#print axioms AcceptX.rearm
end PortEpoch.Physical.Reader.Dawn


