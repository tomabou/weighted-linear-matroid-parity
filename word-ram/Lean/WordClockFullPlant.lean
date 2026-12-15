import WordClockFullDeck
import WordClockPrint
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

namespace SeedStage
variable {r:Bool} {parent dest fromPc nextPc:Nat}
open FiveScanFast (step)

namespace Full
variable {source:Nat→Nat}
structure Presented (source:Nat→Nat) (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (D₀ base len:Nat) (σ:State b f) (p i:Nat) (r:Bool)
    (line:Nat) (names J:Nat→Nat) (parent:Nat):Prop where
  size:Span b (seedHeap x) base len
  range:base≤p ∧ p+5≤base+len
  first:base+2*len≤line
  big:∀k∈roster x i r,base+2*len≤names k
  rear:Cycle.loc line (roster x i r).length≤D₀+96*physical u.n
  descs:∀k∈roster x i r,names k+1<D₀+96*physical u.n
  right:∀k∈roster x i r,index σ (names k)=Pane.address D₀ (physical u.n) (source k)
  active:Access b (p+len) names (roster x i r)
  jumps:WordClockJump.Good (roster x i r) (task x).g.block J
  bank:Cycle.Array σ line (roster x i r) (task x).g.block J names
  rtag:∀k∈Alarm.raw x r (!(task x).g.pos i),
      Label sc (Ground u) V M dec N (index σ (names k+1)) (quoteKey sc x r k)
  ltag:Label sc (Ground u) V M dec N (index σ 11) (firstLeg sc x r i)
  limit:index σ 4=Cycle.loc line (cutAt x i r true)
  arg:index σ 5=(task x).g.block i
  back:index σ 12=parent
  left:index σ 14=Pane.address D₀ (physical u.n) (source i)
  cell:index σ 20=p
  row:index σ 21=p+len

theorem Presented.shift (a:Presented source sc u x dec N V M D₀ base len σ p i r line names J parent)
    (ok:ReadyClock sc u x) (e:Cuts.Frame σ τ) :
    Presented source sc u x dec N V M D₀ base len τ p i r line names J parent:=by
  have l:=a.size.lo;have cap:=a.size.cap
  have keep (i:Nat) (h:i≤21) (t:i≠6) (d:i≠7):index τ i=index σ i:=
    e.keep i (cap.down (by omega)) t d
  refine ⟨a.size,a.range,a.first,a.big,a.rear,a.descs,?_,a.active,a.jumps,a.bank.keep e,?_,?_,(keep 4 (by decide)
    (by decide) (by decide)).trans a.limit,(keep 5 (by decide) (by decide) (by decide)).trans a.arg,
    (keep 12 (by decide) (by decide) (by decide)).trans a.back,
    (keep 14 (by decide) (by decide) (by decide)).trans a.left,
    (keep 20 (by decide) (by decide) (by decide)).trans a.cell,
    (keep 21 (by decide) (by decide) (by decide)).trans a.row⟩
  · intro k hk
    have:=a.big k hk
    exact (e.keep _ ((a.active.cap k hk).down (by omega)) (by omega) (by omega)).trans (a.right k hk)
  · intro k hk
    have m:k∈roster x i r:=by rw [roster,Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort];exact hk
    have:=a.big k m
    rw [e.keep _ (a.active.cap k m) (by omega) (by omega)];exact a.rtag k hk
  · rw [keep 11 (by decide) (by decide) (by decide)];exact a.ltag

theorem Presented.stored (a:Presented source sc u x dec N V M D₀ base len σ p i r line names J parent)
    (ok:ReadyClock sc u x) (plus:role x i=.plus)
    (pick:sourcePop x i r J=some (j,slot))
    (next:index σ 6=Cycle.loc line slot)
    (issued:Burst.Live σ τ p (p+len) (names j)):
    Nonempty (Pad source sc u x dec N V M D₀ base len τ p i r) ∧
      Wired sc u x dec N V M (pair sc x) τ (.leaf (step (task x) (sourceLane x i r))) p parent 0:=by
  have l:=a.size.lo;have sz:=a.range
  have hi:=a.size.cap
  have lim:cutAt x i r true≤(roster x i r).length:=List.length_filter_le _ _
  have mem:=((boundPop pick).resolve_right (Nat.not_lt_of_ge lim)).2
  have st:=follows (initial plus r) a.jumps lim
  unfold sourcePop at pick
  rw [pick] at st
  obtain ⟨s,g,_⟩:=st
  have stay (k:Nat) (large:base+2*len≤k) (sm:Small b k):index τ k=index σ k:=
    issued.keep k sm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have nameAt (k:Nat) (m:k∈roster x i r):
      index τ (names k)=index σ (names k) ∧ index τ (names k+1)=index σ (names k+1):=by
    have hi:=a.active.cap k m
    have lo:=a.big k m
    exact ⟨stay _ lo (hi.down (by omega)),stay _ (by omega) hi⟩
  have k11:index τ (p+1)=index σ 11:=issued.leaf 1 _ rfl
  have d:Nonempty (Pad source sc u x dec N V M D₀ base len τ p i r):=by
    refine ⟨⟨line,names,J,a.first,a.big,a.rear,a.descs,(issued.payload 0 _ rfl).trans a.left,
      fun k h=>(nameAt k h).1.trans (a.right _ h),issued.leaf 4 _ rfl,?_,
      a.bank.hi,a.active,a.jumps,?_,?_⟩⟩
    · intro j' slot' y
      rw [pick] at y
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj y)
      have big:=a.first
      refine ⟨(issued.payload 1 _ rfl).trans (nameAt j mem).1.symm,by omega,
        (issued.payload 2 _ rfl).trans next,(issued.payload 3 _ rfl).trans a.limit,
        (issued.payload 4 _ rfl).trans a.arg,lim,?_⟩
      intro t k eq
      obtain ⟨lt,_⟩:=List.getElem?_eq_some_iff.mp eq
      have room:=a.bank.hi
      obtain ⟨h₀,h₁,h₂⟩:=a.bank.cells t k eq
      unfold Cycle.loc at room
      simp only [snap]
      refine ⟨(stay _ ?_ (room.down ?_)).trans h₀,(stay _ ?_ (room.down ?_)).trans h₁,
        (stay _ ?_ (room.down ?_)).trans h₂⟩
      all_goals unfold Cycle.loc;omega
    · rw [k11];exact a.ltag
    · intro k hk
      have m:k∈roster x i r:=by rw [roster,Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort];exact hk
      rw [(nameAt k m).2];exact a.rtag k hk
  refine ⟨d,?_⟩
  have eq:index τ p=p+1:=issued.leaf 0 _ rfl
  rw [g,Heap.Seed.Wired,Heap.Sound,Option.map_some]
  refine ⟨⟨by omega,hi.down (by omega),?_,fun _=>by omega⟩,(issued.leaf 3 _ rfl).trans a.back,fun _=>eq⟩
  rw [eq,WordAudit.Clock.Heap.tag]
  refine ⟨by omega,by omega,by omega,hi.down (by omega),hi.down (by omega),?_⟩
  have dial:=dials (X:=snap F σ) (p:=10) (names:=names) (side:= !(task x).g.pos i)
    (lane:=r) ok plus a.ltag a.rtag
  obtain ⟨Z,W,quote,lz,rw'⟩:=dial j mem
  exact ⟨Z,W,quote,by rw [k11];exact lz,by rw [issued.leaf 2 _ rfl];exact rw'⟩

theorem Presented.emit (a:Presented source sc u x dec N V M D₀ base len σ p i r line names J parent)
    (ok:ReadyClock sc u x) (plus:role x i=.plus)
    (L:Program b pc win fail fromPc nextPc stop prog)
    (pos:σ.pc.val=pc) (zero:index σ 2=0)
    (gap:index σ 6=Cycle.loc line (cutAt x i r false)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤37 ∧ τ.pc.val=stop ∧ Pinned σ τ p (p+len) ∧
      Heap.Seed.Wired sc u x dec N V M (pair sc x) τ (.leaf (step (task x) (sourceLane x i r))) p parent 0 ∧
      ((step (task x) (sourceLane x i r)).isSome→Nonempty (Pad source sc u x dec N V M D₀ base len τ p i r)):=by
  have lim:cutAt x i r true≤(roster x i r).length:=List.length_filter_le _ _
  have lo:=a.size.lo;have cap:=a.size.cap;have sz:=a.range
  obtain ⟨v,c,g,z,frame,cost⟩:=Cycle.cursor (C:=C) (I:=I) (H:=H)
    L.cursor pos a.bank lim gap a.limit a.arg (L.no.cap.down (Nat.le_add_right _ _))
    (L.yes.cap.down (Nat.le_add_right _ _))
  have b:=a.shift ok frame
  cases e:sourcePop x i r J with
  | none=>
    have st:=follows (initial plus r) a.jumps lim
    unfold sourcePop at e
    rw [e] at st z
    have vn:index v 2=0:=(frame.keep _ (cap.down (by omega)) (by decide) (by decide)).trans zero
    obtain ⟨τ,exe,fin,pre,out⟩:=empty (C:=C) (I:=I) (H:=H)
      (q:=p+len) (x:=x) (u:=u) (sc:=sc) (dec:=dec) (N:=N) (V:=V) (M:=M)
      L.no z b.cell b.back vn (by omega) (cap.down (by omega)) L.exit
    change step (task x) (sourceLane x i r)=none at st
    rw [st]
    exact ⟨τ,c+11,g.append exe,by omega,fin,pre.frame frame,out,by simp⟩
  | some yy=>
    obtain ⟨j,d⟩:=yy
    unfold sourcePop at e
    rw [e] at z
    obtain ⟨pc',next,sel⟩:=z
    have mem:=((boundPop e).resolve_right (Nat.not_lt_of_ge lim)).2
    have big:=a.big j mem
    obtain ⟨τ,exe,fin,out⟩:=Burst.assemble (C:=C) (I:=I) (H:=H)
      L.yes L.leaf L.payload pc' (p:=p) (q:=p+len) (by omega) (by omega)
      (dest:=names j) (by omega) (a.active.cap j mem) L.exit b.cell b.row sel
    obtain ⟨pad,sound⟩:=b.stored ok plus e next out
    have pre:Pinned v τ p (p+len):=
      ⟨fun i h ran d m=>out.keep i h (by omega) (by omega) (by omega) (by omega) (by omega) d m,
        out.data,out.out⟩
    exact ⟨τ,c+26,g.append exe,by omega,fin,pre.frame frame,sound,fun _=>pad⟩

#print axioms Presented.emit
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU


