import WordClockMerge
import WordCPUFork
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

def feed (reg:Nat) : List Code :=
  [.ordinary (.mov (.reg reg) (.ptr 11)),.ordinary (.inc (.reg 11) (.reg 11))]

def reader (stop pc:Nat) : List Code :=
  [.ordinary (.le (.reg 12) (.reg 11) stop)] ++
  feed 6 ++ feed 7 ++ feed 8 ++ feed 9 ++ feed 10 ++ [.ordinary (.jump pc)]

def advance (σ:State b f) (reg:Nat) :=
  set (set σ reg (labelAt σ (.ptr 11))) 11 (index σ 11+1)

theorem feed_code (L:Lines b start (reader stop pc) prog)
    (rank:6≤src) (last:src≤10) :
    Lines b (start+(1+2*(src-6))) (feed src) prog := by
  have lim:Small b (start+12):=L.cap
  constructor
  · change Small b (start+(1+2*(src-6))+2)
    exact lim.down (by omega)
  intro i hi
  change i<2 at hi
  rw [Nat.add_assoc,L.line _ (show _<12 by omega)]
  have s:src=6 ∨ src=7 ∨ src=8 ∨ src=9 ∨ src=10:=by omega
  have j:i=0 ∨ i=1:=by omega
  rcases s with rfl|rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl <;> rfl

structure Read (σ τ:State b f) (src pos t:Nat) : Prop where
  pc:τ.pc.val=pos+2
  head:index τ src=t
  shifted:index τ 11=index σ 11+1
  keep:∀i,Small b i→i≠11→i≠src→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem feed_run (L:Lines b pos (feed src) prog) (atPc:σ.pc.val=pos)
    (low:src<11) (min:12<index σ 11) (max:Small b (index σ 11+1))
    (record:index σ (index σ 11)=i) :
    Run C I prog ⟨σ,H⟩ (.step ⟨advance σ src,H⟩) 2 ∧ Read σ (advance σ src) src pos i := by
  have lim:Small b (pos+2):=L.cap
  let t:=set σ src (labelAt σ (.ptr 11))
  have first:t.pc.val=pos+1:=setpc atPc (lim.down (by omega))
  have s11:Small b 11:=max.down (by omega)
  have small:Small b src:=max.down (by omega)
  have f:index t 11=index σ 11:=Probe.set_index s11 small (by omega)
  constructor
  · refine .more (L.issue (i:=0) (op:=.mov (.reg src) (.ptr 11)) (τ:=t)
      (show 0<2 by decide) atPc rfl rfl)
      (.one (L.issue (i:=1) (op:=.inc (.reg 11) (.reg 11)) (show 1<2 by decide) first rfl ?_))
    change Next.step (set t 11 (index t 11+1))=_
    rw [f];rfl
  refine ⟨setpc first lim,?_,set_ok max,?_,rfl,rfl⟩
  · unfold advance
    rw [Probe.set_index small s11 (by omega),set_ok (show Small b (labelAt σ (.ptr 11))
      from (σ.ix _).isLt),value,record]
  intro j sj hj ne
  exact (Probe.set_index sj s11 hj).trans (Probe.set_index sj small ne)

structure Raw (σ:State b f) (base:Nat) (ns:List Nat) : Prop where
  lo:12<base
  hi:Small b (base+ns.length)
  head:index σ 11=base
  cells:∀d i,ns[d]?=some i→index σ (base+d)=i

variable {ns:List Nat}

theorem Raw.pull (raw:Raw σ base (i::ns))
    (L:Lines b pos (feed src) prog) (atPc:σ.pc.val=pos)
    (low:src<11) :
    Run C I prog ⟨σ,H⟩ (.step ⟨advance σ src,H⟩) 2 ∧
    Read σ (advance σ src) src pos i ∧ Raw (advance σ src) (base+1) ns := by
  have m:=raw.lo
  have n:=raw.hi
  rw [List.length_cons] at n
  have old:=raw.head
  obtain ⟨r,e⟩:=feed_run (C:=C) (I:=I) (H:=H) L atPc low
    (by omega) (n.down (by omega)) (show index σ (index σ 11)=i by rw [old];exact raw.cells 0 i rfl)
  refine ⟨r,e,by omega,n.down (by omega),by rw [e.shifted,old],?_⟩
  intro d z hit
  have lt:d<ns.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (n.down (by omega)) (by omega) (by omega),show base+1+d=base+(d+1) by omega]
  exact raw.cells _ _ hit

structure Assigned (σ τ:State b f) (s a b₀ o l r:Nat) : Prop where
  atPc:τ.pc.val=s
  left:index τ 6=a
  right:index τ 7=b₀
  target:index τ 8=o
  half:index τ 9=l
  finish:index τ 10=r
  keep:∀i,Small b i→(i<6 ∨ 11<i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

variable {a b₀ o l r₀:Nat}

theorem read_run (L:Lines b start (reader stop pc) prog) (atPc:σ.pc.val=start)
    (room:Small b pc) (more:index σ 11<index σ 12)
    (tape:Raw σ base (a::b₀::o::l::r₀::ns)) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 12 ∧
      Assigned σ τ pc a b₀ o l r₀ ∧ Raw τ (base+5) ns := by
  have lim:Small b (start+12):=L.cap
  have sm:∀i,i≤12→Small b i:=fun i h=>(inside σ 11).down (by have:=tape.lo;have:=tape.head;omega)
  let σ0:=next σ
  have a0:Raw σ0 base (a::b₀::o::l::r₀::ns):=⟨tape.lo,tape.hi,tape.head,tape.cells⟩
  have first:σ0.pc.val=start+1:=nextpc atPc (lim.down (by omega))
  have r0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨σ0,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 12) (.reg 11) stop) (show 0<12 by decide) atPc rfl ?_
    change Next.step (if index σ 12≤index σ 11 then _ else _)=_
    rw [ite_eq_right (Nat.not_le_of_gt more)]
  let σ1:=advance σ0 6
  obtain ⟨r1,p1,a1⟩:=a0.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=6) (by decide) (by decide)) first (by decide)
  let σ2:=advance σ1 7
  obtain ⟨r2,p2,a2⟩:=a1.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=7) (by decide) (by decide)) p1.pc (by decide)
  let σ3:=advance σ2 8
  obtain ⟨r3,p3,a3⟩:=a2.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=8) (by decide) (by decide)) p2.pc (by decide)
  let σ4:=advance σ3 9
  obtain ⟨r4,p4,a4⟩:=a3.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=9) (by decide) (by decide)) p3.pc (by decide)
  let σ5:=advance σ4 10
  obtain ⟨r5,p5,a5⟩:=a4.pull (C:=C) (I:=I) (H:=H)
    (feed_code L (src:=10) (by decide) (by decide)) p4.pc (by decide)
  have end₀:WordRAM.Native.Tick C I prog ⟨σ5,H⟩ (.step ⟨go σ5 pc,H⟩) 1:=
    L.issue (i:=11) (op:=.jump pc) (show 11<12 by decide) p5.pc rfl rfl
  refine ⟨_,.more r0 (r1.append (r2.append (r3.append (r4.append (r5.append (.one end₀)))))),
    ⟨idx_eq room,?_,?_,?_,?_,?_,?_,rfl,rfl⟩,
    ⟨a5.lo,a5.hi,a5.head,a5.cells⟩⟩
  all_goals try change index σ5 _=_
  · rw [p5.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p4.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p3.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p2.keep 6 (sm 6 (by decide)) (by decide) (by decide),
        p1.head]
  · rw [p5.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p4.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p3.keep 7 (sm 7 (by decide)) (by decide) (by decide),
        p2.head]
  · rw [p5.keep 8 (sm 8 (by decide)) (by decide) (by decide),
        p4.keep 8 (sm 8 (by decide)) (by decide) (by decide),
        p3.head]
  · rw [p5.keep 9 (sm 9 (by decide)) (by decide) (by decide),
        p4.head]
  · rw [p5.head]
  intro i si off
  change index σ5 i=_
  exact (p5.keep i si (by omega) (by omega)).trans
    ((p4.keep i si (by omega) (by omega)).trans
    ((p3.keep i si (by omega) (by omega)).trans
    ((p2.keep i si (by omega) (by omega)).trans (p1.keep i si (by omega) (by omega)))))

#print axioms read_run
#print axioms Raw.pull
end Clock.Agenda
end WordAudit

