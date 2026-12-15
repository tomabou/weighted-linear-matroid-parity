import WordClockGapSigned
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

instance decOut (j:Nat):Decidable (out j):=by unfold out;infer_instance

def candidate (s:Slots) (lane:Bool):=if lane then s (s 8)+1 else s (s (s 8))

structure Edge (s:Slots) (x:Sheet F P) (sc:Scalars P) (u:Input F P) (name:Nat→Nat)
    (lane sideBit up:Bool) (i:Nat) (V:Store) (M:Nat→Int) (mapping:Coord→Option Nat)
    (m:Nat) (resultBit:Bool):Prop where
  snd:s 8<s 9
  pointer:16<s (s 8)
  row:16<s (s (s 8))
  role_:role x i=.plus
  label:Alarm.Label sc (Ground u) V M mapping m (s (candidate s lane)) (Cuts.launch sc x i lane)
  zero:s 2=0
  origin:Bias.Focused sc u x V M mapping m (s 17)
  pos:0<s 17
  flag:s 31=0→first x=none
  key:0<s 31→Cuts.Pivot sc u x true mapping m (s 28) (s 29) V M
  empty:s 10≤s 11→ resultBit=true
  present:s 11<s 10→∃j, j∈raw x lane sideBit ∧ resultBit=prior x lane up i j ∧
    17<s 10 ∧ 16<s (s 10-1) ∧ s (s (s 10-1)+1)=name j

theorem route
    (L:Layout b pc lane up prog) (bids:ReadyClock sc u x)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (e:Edge s x sc u name lane sideBit up i V M mapping m resultBit)
    (low:Capped s n) (sm:Small b (n+8)) (room:Small b 31):
    ∃Y t q,Run C I prog ⟨view σ s pc,H⟩
      (.step ⟨view σ t (chosen pc resultBit),Y⟩) q ∧
      q≤282+2427*r+209*w ∧ Virtual.Table Y V M m r w K ∧
      Capped t (n+8) ∧ t 14=s (s (s 8)) ∧ ∀j,out j→t j=s j:=by
  have begin₀:=select (C:=C) (I:=I) (σ:=σ) (H:=H) L.first
    (room.down (by decide)) low (sm.down (by omega))
  rw [ite_eq_right (Nat.not_le.mpr e.snd)] at begin₀
  obtain ⟨v,d,td,te,kv⟩:= peek s e.pointer
  have next₀:=begin₀.append (d.compile L.heads (room.down (by decide)) low (sm.down (by omega)))
  have lowv:=d.boundary low
  have end₀:=select (C:=C) (I:=I) (σ:=σ) (H:=H) L.empty
    (room.down (by decide)) lowv (sm.down (by omega))
  rw [kv 10 (by decide),kv 11 (by decide)] at end₀
  have down:Capped v (n+8):=fun j=>Nat.le_trans (lowv j) (by omega)
  by_cases blank:s 10≤s 11
  · rw [ite_eq_left blank] at end₀
    rw [e.empty blank]
    exact ⟨H,v,_,next₀.append end₀,by omega,eq.table,down,te,kv⟩
  rw [ite_eq_right blank] at end₀
  have reach:=next₀.append end₀
  obtain ⟨j,h,result,high,head,rx⟩:=e.present (by omega)
  have skip₀:=select (C:=C) (I:=I) (σ:=σ) (H:=H) L.miss
    (room.down (by cases up<;>decide)) lowv (sm.down (by omega))
  rw [kv 2 (by decide),kv (guard up) (by cases up<;>decide),e.zero] at skip₀
  by_cases no:s (guard up)≤0
  · rw [ite_eq_left no] at skip₀
    have u:up=true:=by cases up <;>simp [guard] at no ⊢;have:=e.snd;omega
    subst up
    rw [result,allPrior bids e.role_ h (e.flag (Nat.eq_zero_of_le_zero no))]
    exact ⟨H,v,_,reach.append skip₀,by omega,eq.table,down,te,kv⟩
  rw [ite_eq_right no] at skip₀
  obtain ⟨t,d',a,b,keep⟩:=shown v lane (by rw [kv 10 (by decide)];exact high)
  have flight:=(reach.append skip₀).append
    (d'.compile L.read (room.down (by cases lane<;>decide)) lowv sm)
  rw [show width (showArgs lane)=6 by cases lane <;>decide] at flight
  have kt (j:Nat) (off:out j):t j=s j:=
    (keep j (by unfold out at off;omega) (by unfold out at off;omega)).trans (kv j off)
  have send:t 16=candidate s lane:=by rw [b,td,te];rfl
  have head':t 15=s (s 10-1)+1:=by rw [a,kv 10 (by decide),kv _ (by unfold out;omega)]
  have wide:out (candidate s lane):=by
    unfold candidate out;have:=e.pointer;have:=e.row;split<;>omega
  have label:=e.label
  have orig:=e.origin
  have pos:=e.pos
  have key:=e.key
  rw [←kt _ wide,←send] at label
  rw [←kt 17 (by decide)] at orig pos
  rw [←kt 28 (by decide),←kt 29 (by decide)] at key
  have signed₀:=signed (C:=C) (I:=I) (σ:=σ) L bids e.role_ h eq label
    (by rw [head',kt _ (by unfold out;omega),rx]) orig pos
    (fun hup=>key (by rw [hup] at no;exact Nat.lt_of_not_ge no)) (d'.boundary lowv) sm room
  obtain ⟨Y,q,ev,bill,tbl⟩:=signed₀
  rw [result]
  exact ⟨Y,t,_,flight.append ev,by omega,tbl,d'.boundary lowv,(keep 14 (by decide) (by decide)).trans te,kt⟩

#print axioms route
end Gap
end Clock.Agenda
end WordAudit
