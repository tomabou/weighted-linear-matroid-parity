import WordClockGapBoard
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

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}


namespace Gap
open Cuts (bank gap mask dir)
variable {up:Bool} {rx tx:List Nat}

open WordClockMin (role first pair cutoff bid)
variable {r₂ r₃:Nat}

open WordAudit.Foreign.Weave
variable {s t:Slots}

variable {resultBit:Bool}

variable {postPtr:Nat→Nat}

def fee (r w k:Nat):=1+k*(292+2427*r+209*w)

theorem sweepRun {limit:Nat→Nat}
    (L:Layout b pc lane up prog) (bids:ReadyClock sc u x)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (a:Board s x sc u name postPtr lane sideBit up tx rx line V M mapping m)
    (live:Sweep (prior x lane up) limit tx rx)
    (uniq:∀i∈tx,∀j∈tx,postPtr i=postPtr j→i=j)
    (low:Capped s n) (sm:Small b (n+16*(tx.length+rx.length))) (room:Small b 31):
    ∃Y t q,Run C I prog ⟨view σ s pc,H⟩
      (.step ⟨view σ t (pc+27),Y⟩) q ∧
      q≤fee r w (tx.length+rx.length) ∧
      (∀i∈tx,t (postPtr i+offset lane up)=loc line (limit i)) ∧
      (∀j,cold tx postPtr lane up j→t j=s j) ∧ Capped t (n+16*(tx.length+rx.length)):=by
  induction live generalizing s H n with
  | nil rs=>
    have begin₀:=select (C:=C) (I:=I) (σ:=σ) (H:=H) L.first
      (room.down (by decide)) low (sm.down (by omega))
    have endAt:=a.stop
    rw [ite_eq_left (by simpa using le_of_eq endAt)] at begin₀
    exact ⟨H,s,1,begin₀,by unfold fee;omega,by simp,fun _ _=>rfl,fun j=>Nat.le_trans (low j) (by omega)⟩
  | @emit i xs ys edge bound _ ih=>
    obtain ⟨evt,cellEq,hi⟩:=a.edge (resultBit:=true) (fun j h=>(edge j h).symm) (fun _=>rfl)
    obtain ⟨Y,v,q,run,bill,eq',low',edit⟩:=changeStep (C:=C) (I:=I) (σ:=σ)
      L bids eq evt low (sm.down (by simp;omega)) room
    have a':Board v x sc u name postPtr lane sideBit up xs ys line V M mapping m:=
      a.update edit (by simp)
    obtain ⟨Z,t,k,tail,rest,wrote,fixed,cap'⟩:=ih eq' a'
      (fun j mj k mk=>uniq j (List.mem_cons_of_mem _ mj) k (List.mem_cons_of_mem _ mk)) low' (sm.down (by simp;omega))
    refine ⟨Z,t,_,run.append tail,?_,?_,?_,fun j=>Nat.le_trans (cap' j) (by simp;omega)⟩
    · rw [List.length_cons,Nat.add_right_comm,fee,Nat.add_mul,one_mul]
      unfold fee at rest
      omega
    · intro j m
      by_cases h:j∈xs
      · exact wrote j h
      have h' : j=i:=by simpa [h] using m
      subst j
      have rep:¬∃j∈xs,postPtr i=postPtr j:=by
        rintro ⟨j,mj,eqj⟩
        have same:=uniq i (by simp) j (List.mem_cons_of_mem _ mj) eqj
        exact h (same.symm ▸ mj)
      have tag:cold xs postPtr lane up (postPtr i+offset lane up):=by
        refine ⟨by unfold safe out;omega,fun j t k=>rep ⟨j,t,by omega⟩⟩
      rw [fixed _ tag,←cellEq,edit.wrote rfl,a.cursor,bound]
    · intro j hj
      rw [fixed _ ⟨hj.1,fun k m=>hj.2 k (List.mem_cons_of_mem _ m)⟩]
      exact edit.preserved _ hj.1 (fun _=>by rw [cellEq];exact hj.2 i (by simp))
  | @skip i j xs ys edge _ ih=>
    obtain ⟨evt,_,_⟩:=a.edge (resultBit:=false)
      (fun k h=>by simp at h;subst k;exact edge.symm) (by simp)
    obtain ⟨Y,v,q,run,bill,eq',low',edit⟩:=changeStep (C:=C) (I:=I) (σ:=σ)
      L bids eq evt low (sm.down (by simp;omega)) room
    have a':Board v x sc u name postPtr lane sideBit up (i::xs) ys line V M mapping m:=
      a.update edit (by simp)
    obtain ⟨Z,t,k,tail,rest,wrote,fixed,cap'⟩:=ih eq' a' uniq low' (sm.down (by simp;omega))
    refine ⟨Z,t,_,run.append tail,?_,wrote,?_,fun j=>Nat.le_trans (cap' j) (by simp;omega)⟩
    · rw [show (i::xs).length+(j::ys).length=((i::xs).length+ys.length)+1 by simp [Nat.add_assoc],fee,Nat.add_mul,one_mul]
      unfold fee at rest
      omega
    intro j hj
    exact (fixed _ hj).trans (edit.preserved _ hj.1 (by simp))

#print axioms sweepRun
end Gap
end Clock.Agenda
end WordAudit
