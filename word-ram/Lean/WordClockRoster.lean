import WordClockFlow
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

def registerFee (x:Sheet F P) (d:Nat):=Gather.cost (task x).xs.length (2^d)+1

def HaveLane (τ:State b f) (base pc d p q:Nat) (x:Sheet F P) (lane sideBit:Bool) (name:Nat→Nat):=
  (raw x lane sideBit=[] ∧ τ.pc.val=exitPc pc ∧ index τ 8=q) ∨
  (∃xs i k,raw x lane sideBit=xs++[i] ∧ (xs++[i]).length+k=2^d ∧
    Tape τ (agendaPc pc) base (agenda d p q (2^d)) ∧
    Loaded τ (seed d p q) name (pad (xs++[i]) i k) ∧ index τ 13=q ∧ index τ 14=q+2^d)

structure Roster (σ:State b f) (x:Sheet F P) (lane sideBit:Bool) (d:Nat) (name:Nat→Nat):Prop where
  table:Gather.Table (index σ) (task x).xs name (admitted x lane sideBit)
  order:index σ 6+(task x).xs.length=index σ 7
  length:(raw x lane sideBit).length≤2^d
  one:∀ i∈raw x lane sideBit,∀j∈raw x lane sideBit,name i=name j→i=j
  pos:∀i∈raw x lane sideBit,name i≠0

theorem build (L:Flow b pc prog) (plan:Pattern σ base d p q)
    (a:Roster σ x lane sideBit d name)
    (entry:σ.pc.val=pc) (range:Arena.Low σ n) (cap:Small b (n+registerFee x d)):
    ∃τ g,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) g ∧ g≤registerFee x d ∧
      Cleared σ τ d p q ∧ HaveLane τ base pc d p q x lane sideBit name:=by
  have k:=plan.region.left;have e:=plan.region.right;have w:=plan.baseHigh
  have k₀:=plan.r8
  have t:=either d p q
  have high:22<index σ 8:=by omega
  obtain ⟨v,ev,out,frame⟩:=Gather.fill a.table high a.order plan.r21 plan.r22.symm a.length
  have peak:Small b (WordAudit.Foreign.Weave.peak Gather.full):=plan.hi.down (by
    have u:WordAudit.Foreign.Weave.peak Gather.full=22:=by decide
    omega)
  have s:WordAudit.Foreign.Weave.Capped (index σ) n:=fun i=>range (idx b i)
  obtain ⟨y,fee,r,bill,pos,eq,data,z⟩:=WordAudit.Foreign.Weave.realize (H:=H) (C:=C) (I:=I)
    ev L.gather peak entry s (cap.down (by unfold registerFee;omega))
  have c:Cleared σ y d p q:=by
    refine ⟨?_,data,z⟩
    intro j sm ok off
    unfold clearBand at off
    have hit:=plan.r22
    exact (eq _ sm).trans (frame _ (by unfold Gather.safe;omega) (by omega))
  have zero:index y 2=0:=(c.same 2 (plan.hi.down (by omega)) (by decide)
    (by unfold clearBand;omega)).trans plan.r2
  have small:Small b (exitPc pc):=by
    have h:=L.squash.cap;rw [WordAudit.Foreign.Weave.span] at h;exact h
  have h10:=eq 10 (plan.hi.down (by omega));have h8:=eq 8 (plan.hi.down (by omega))
  rcases out with ⟨empty,ten,eight⟩|⟨ys,i,k,full,ten,_,len,stored⟩
  · have tick:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨go y (exitPc pc),H⟩) 1:=by
      refine L.test.issue (i:=0) (op:=.le (.reg 10) (.reg 2) (exitPc pc)) (show 0<1 by decide) pos rfl ?_
      change Next.step (if index y 10≤index y 2 then _ else _)=_
      rw [ite_eq_left (by omega)]
    exact ⟨_,_,r.append (.one tick),Nat.add_le_add_right bill _,
      ⟨c.same,c.data,c.out⟩,.inl ⟨empty,idx_eq small,h8.trans (eight.trans plan.r13)⟩⟩
  · have m:i∈raw x lane sideBit:=by rw [show raw x lane sideBit=ys++[i] from full];simp
    have ne:=a.pos _ m
    have tick:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨next y,H⟩) 1:=by
      refine L.test.issue (i:=0) (op:=.le (.reg 10) (.reg 2) (exitPc pc)) (show 0<1 by decide) pos rfl ?_
      change Next.step (if index y 10≤index y 2 then _ else _)=_
      rw [ite_eq_right (by omega)]
    have pc':(next y).pc.val=agendaPc pc:=nextpc pos L.test.cap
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

#print axioms build
end Clock.Agenda
end WordAudit
