import WordClockLane
import WordSpotSpill
import WordSpotSort
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)
def gatePcAll (pc:Nat):=pc+width Gather.stock
def agendaPcAll (pc:Nat):=gatePcAll pc+1
def controlPcAll (pc:Nat):=agendaPcAll pc+12
def squeezePcAll (pc:Nat):=controlPcAll pc+15
def exitPcAll (pc:Nat):=squeezePcAll pc+width Squeeze.machine
def laneCodeAll (pc:Nat):List Code:=emit Gather.stock pc ++
  (gate (exitPcAll pc) ++ (reader (squeezePcAll pc) (controlPcAll pc) ++
    (Merge.code (controlPcAll pc) (agendaPcAll pc) ++ emit Squeeze.machine (squeezePcAll pc))))

structure FlowAll (b pc:Nat) (prog:List Code):Prop where
  gather:Lines b pc (emit Gather.stock pc) prog
  test:Lines b (gatePcAll pc) (gate (exitPcAll pc)) prog
  sort:Program b (agendaPcAll pc) (squeezePcAll pc) (controlPcAll pc) prog
  squash:Lines b (squeezePcAll pc) (emit Squeeze.machine (squeezePcAll pc)) prog

open WordRAM.FieldCPU.Repair.Reseat (At)
theorem placeAll (location:At pc (laneCodeAll pc) prog) (room:Small b (exitPcAll pc)):
    FlowAll b pc prog:=by
  have h:=location.split (WordAudit.Foreign.Weave.span Gather.stock pc)
  have g:=h.2.split (n:=1) rfl
  have l:=g.2.split (n:=12) rfl
  have t:=l.2.split (n:=15) rfl
  have k:Small b (squeezePcAll pc):=room.down (Nat.le_add_right _ _)
  have v:Small b (controlPcAll pc):=k.down (Nat.le_add_right _ _)
  have z:Small b (agendaPcAll pc):=v.down (Nat.le_add_right _ _)
  have y:Small b (gatePcAll pc):=z.down (Nat.le_add_right _ _)
  exact ⟨h.1.lines (WordAudit.Foreign.Weave.span ..) y,g.1.lines rfl z,
    ⟨l.1.lines rfl v,t.1.lines rfl k,k⟩,t.2.lines (WordAudit.Foreign.Weave.span ..) room⟩

def registerFeeAll (x:Sheet F P) (d:Nat):=Gather.cost (united x).length (2^d)+1

def HaveLaneAll (τ:State b f) (base pc d p q:Nat) (x:Sheet F P) (name:Nat→Nat):=
  (united x=[] ∧ τ.pc.val=exitPcAll pc ∧ index τ 8=q) ∨
  (∃xs i k,united x=xs++[i] ∧ (xs++[i]).length+k=2^d ∧
    Tape τ (agendaPcAll pc) base (agenda d p q (2^d)) ∧
    Loaded τ (seed d p q) name (pad (xs++[i]) i k) ∧ index τ 13=q ∧ index τ 14=q+2^d)

structure RosterAll (σ:State b f) (x:Sheet F P) (d:Nat) (name:Nat→Nat):Prop where
  table:Squeeze.row (index σ) (index σ 6) name (united x)
  source:index σ 8<index σ 6
  order:index σ 6+(united x).length=index σ 7
  length:(united x).length≤2^d
  one:∀ i∈united x,∀j∈united x,name i=name j→i=j
  pos:∀i∈united x,name i≠0

theorem buildAll (L:FlowAll b pc prog) (plan:Pattern σ base d p q)
    (a:RosterAll σ x d name)
    (entry:σ.pc.val=pc) (range:Arena.Low σ n) (cap:Small b (n+registerFeeAll x d)):
    ∃τ g,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) g ∧ g≤registerFeeAll x d ∧
      Cleared σ τ d p q ∧ HaveLaneAll τ base pc d p q x name:=by
  have k:=plan.region.left;have e:=plan.region.right;have w:=plan.baseHigh
  have k₀:=plan.r8
  have t:=either d p q
  have high:22<index σ 8:=by omega
  obtain ⟨v,ev,out,frame⟩:=Gather.stockpile a.table high a.source a.order plan.r21 plan.r22.symm a.length
  have peak:Small b (WordAudit.Foreign.Weave.peak Gather.stock):=plan.hi.down (by
    have u:WordAudit.Foreign.Weave.peak Gather.stock=22:=by decide
    omega)
  have s:WordAudit.Foreign.Weave.Capped (index σ) n:=fun i=>range (idx b i)
  obtain ⟨y,fee,r,bill,pos,eq,data,z⟩:=WordAudit.Foreign.Weave.realize (H:=H) (C:=C) (I:=I)
    ev L.gather peak entry s (cap.down (by unfold registerFeeAll;omega))
  have c:Cleared σ y d p q:=by
    refine ⟨?_,data,z⟩
    intro j sm ok off
    unfold clearBand at off
    have hit:=plan.r22
    exact (eq _ sm).trans (frame _ (by unfold Gather.safe;omega) (by omega))
  have zero:index y 2=0:=(c.same 2 (plan.hi.down (by omega)) (by decide)
    (by unfold clearBand;omega)).trans plan.r2
  have small:Small b (exitPcAll pc):=by
    have h:=L.squash.cap;rw [WordAudit.Foreign.Weave.span] at h;exact h
  have h10:=eq 10 (plan.hi.down (by omega));have h8:=eq 8 (plan.hi.down (by omega))
  rcases out with ⟨empty,ten,eight⟩|⟨ys,i,k,full,ten,_,len,stored⟩
  · have tick:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨go y (exitPcAll pc),H⟩) 1:=by
      refine L.test.issue (i:=0) (op:=.le (.reg 10) (.reg 2) (exitPcAll pc)) (show 0<1 by decide) pos rfl ?_
      change Next.step (if index y 10≤index y 2 then _ else _)=_
      rw [ite_eq_left (by omega)]
    exact ⟨_,_,r.append (.one tick),Nat.add_le_add_right bill _,
      ⟨c.same,c.data,c.out⟩,.inl ⟨empty,idx_eq small,h8.trans (eight.trans plan.r13)⟩⟩
  · have m:i∈united x:=by rw [show united x=ys++[i] from full];simp
    have ne:=a.pos _ m
    have tick:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨next y,H⟩) 1:=by
      refine L.test.issue (i:=0) (op:=.le (.reg 10) (.reg 2) (exitPcAll pc)) (show 0<1 by decide) pos rfl ?_
      change Next.step (if index y 10≤index y 2 then _ else _)=_
      rw [ite_eq_right (by omega)]
    have pc':(next y).pc.val=agendaPcAll pc:=nextpc pos L.test.cap
    have cp:Cleared σ (next y) d p q:=⟨c.same,c.data,c.out⟩
    obtain ⟨at',a13,a14⟩:=plan.forward cp pc'
    rw [full] at len stored
    refine ⟨_,_,r.append (.one tick),Nat.add_le_add_right bill _,cp,
      .inr ⟨ys,i,k,full,len,at',?_,a13,a14⟩⟩
    intro j l h
    have hj:j<(pad (ys++[i]) i k).length:=(List.getElem?_eq_some_iff.mp h).choose
    rw [pad,List.length_append,List.length_replicate,len] at hj
    rw [←plan.r8]
    have sm:Small b (index σ 8+j):=(inside σ 22).down (by have:=plan.r22;omega)
    exact (eq _ sm).trans (stored j l h)

def priceAll (x:Sheet F P) (r w d:Nat):=registerFeeAll x d+trimmedFee r w d

theorem sortLaneAll (bids:ReadyClock sc u x)
    (L:WordRAM.FieldCPU.Repair.Reseat.At pc (laneCodeAll pc) prog) (sm:Small b (exitPcAll pc))
    (a:RosterAll σ x d name) (plan:Pattern σ base d p q)
    (eq:Broadcast x H name mapping m r w (grand u) K V M sc)
    (pos:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+priceAll x r w d)):
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=exitPcAll pc ∧
      Loaded τ q name (population x) ∧
      index τ 8=q+(population x).length ∧
      Broadcast x Y name mapping m r w (grand u) K V M sc ∧
      LaneFrame σ τ d p q ∧ Scratch.Washed H Y ∧ Arena.Low τ (n+cost) ∧ cost≤priceAll x r w d:=by
  have at':=placeAll L sm
  obtain ⟨y,c,run,pay,frame,endAt⟩:=buildAll (C:=C) (I:=I) (H:=H) at' plan a pos low
    (cap.down (by unfold priceAll;omega))
  have next:Arena.Low y (n+c):=Arena.bound low lit run
  rcases endAt with ⟨empty,pc',head⟩|⟨ys,i,k,full,len,ready,source,r13,r14⟩
  · have e:population x=[]:=by rw [population,empty];simp
    refine ⟨y,H,c,run,pc',?_,by rw [e,List.length_nil,Nat.add_zero];exact head,eq,
      ⟨?_,frame.data,frame.out⟩,Scratch.Washed.of_clean (Scratch.Clean.same H),next,by unfold priceAll;omega⟩
    · rw [e];intro j i h;simp at h
    intro j s r h
    exact frame.same j s (by unfold quiet at r;omega) h
  have pos':=a.pos;have inj:=a.one
  rw [full] at pos' inj
  have lit':Address.static (erase prog)≤n+c:=Nat.le_trans lit (Nat.le_add_right _ _)
  obtain ⟨τ,Y,t,exec,z,done,ptr,mem,chg,clean,bill⟩:=
    allWashed (C:=C) (I:=I) at'.sort bids at'.squash full.symm ready plan.region eq source len
      inj pos' r13 r14 (Nat.lt_trans (by decide) plan.baseHigh) next lit'
      (cap.down (by unfold priceAll;omega))
  refine ⟨τ,Y,_,run.append exec,z,done,ptr,mem,⟨?_,chg.data.trans frame.data,chg.out.trans frame.out⟩,
    clean,Arena.bound low lit (run.append exec),by unfold priceAll;omega⟩
  intro j sj h band
  exact (chg.keep _ sj (by unfold quiet at h;omega) band.1 band.2).trans
    (frame.same _ sj (by unfold quiet at h;omega) band)


#print axioms sortLaneAll
end Clock.Agenda
end WordAudit
