import WordAuditModule
import WordAuditRate
import WordCPUFork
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

namespace Foreign.Notify
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} 
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

open WordOrbit (Invoice Chain)
open WordRelative.Source (Phase Journal)

theorem exponent {G:Nat} (positive:0<G) : 2^(depth (6*G))≤48*G := by
  have e:=Nat.log2_self_le (n:=2*(6*G)) (by omega)
  unfold depth
  rw [Nat.pow_add]
  omega

theorem workspace {G:Nat} (positive:0<G) (cols:n≤6*G) (live:0<n) :
    let d:=depth (6*G)
    (Agenda.agenda d p q n).length+(Bisect.tree d q n base).length+2*n≤288*G := by
  intro d
  have lim:2^d≤48*G:=exponent positive
  have jobs:=Agenda.agenda_size d p q n
  have tree:=Bisect.count d q n base live (Nat.le_trans cols room)
  omega

theorem allowance {G:Nat} (positive:0<G) (cols:n≤6*G) :
    price G r w (depth (6*G)) n≤384*lane G r w := by
  let d:=depth (6*G)
  have lim:2^d≤48*G:=exponent positive
  have scan:=Nat.mul_le_mul_right (45+queryCost r w 2) (Nat.mul_le_mul_right d cols)
  have wide:=Nat.mul_le_mul_left d positive
  change d*1≤d*G at wide
  rw [Nat.mul_one] at wide
  rw [Nat.mul_add (6*G*d),Nat.mul_assoc 6 G d,Nat.mul_comm G d] at scan
  unfold price Bisect.fee Agenda.sortCharge lane
  change 33+28*G+(14*2^d+n*d*(45+queryCost r w 2)+14+d*(18+96*G))≤
    384*(6*G*d*queryCost r w 2+(d+2)*G)
  rw [Nat.mul_add d,Nat.mul_left_comm d 96,Nat.add_mul d 2,
    Nat.mul_assoc 6 G d,Nat.mul_comm G d]
  omega

def scheduled (u:Input F P) (v:Invoice F P) (r w:Nat) :=
  (v.tick.children.map (fun j=>price (grand u) r w (depth (6*grand u))
    (chosen v.tick.base j).length)).sum

def billed (u:Input F P) (v:Invoice F P) (d r w m k:Nat) :=
  scheduled u v r w+(WordOrbit.jobs v d).length*insertCost r w m k

theorem native_debit {bill:Bill} {v:Invoice F P}
    (track:Tracked u x D) (_paid:Debit a D y E bill)
    (issue:Issued u x bill D E v.tick) (pos:0<grand u) (d r w m k:Nat) :
    billed u v d r w m k ≤ 384*rate (grand u) d r w m k * eventSlots v := by
  obtain ⟨_,active⟩:=track
  have cap:v.tick.children.length≤eventSlots v:=by unfold eventSlots;omega
  have prices:scheduled u v r w≤eventSlots v*(384*lane (grand u) r w):=by
    unfold scheduled
    refine Nat.le_trans (sum_cap _ _ _ ?_) (Nat.mul_le_mul_right _ cap)
    intro i _
    rw [issue.whereAt]
    exact allowance pos (Nat.le_trans (List.length_filter_le _ _) (a.state.bounded active).2)
  have copy:=Nat.mul_le_mul_right (insertCost r w m k) (registrations v d)
  unfold billed rate
  rw [Nat.mul_comm _ (eventSlots v),Nat.mul_add,Nat.mul_add]
  refine Nat.add_le_add prices (Nat.le_trans copy ?_)
  rw [Nat.mul_comm (8+6*d),Nat.mul_assoc (eventSlots v),←Nat.mul_assoc 384 (8+6*d),
    Nat.mul_assoc 384]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))

variable {ls:List (Invoice F P)} {ts:List (WordAudit.Tick F P)} {c0:Cursor sc u}

theorem native_chain (p:Chain a D y E bs ts ls) (track:Tracked u x D) (pos:0<grand u)
    (d r w m k:Nat) :
    (ls.map (fun v=>billed u v d r w m k)).sum≤
      384*rate (grand u) d r w m k*WordRAM.Native.slots ls := by
  induction p with
  | stop=>simp [WordRAM.Native.slots,WordOrbit.clocks,WordOrbit.covered,WordOrbit.exposed,WordOrbit.marked]
  | cons _ paid issue _ _ _ _ ih=>
    rw [List.map_cons,List.sum_cons,WordRAM.Native.slots_cons,Nat.mul_add]
    exact Nat.add_le_add (native_debit track paid issue pos d r w m k) (ih paid.next)


variable {l:Nat}

theorem native_phase (ph:Phase c0 ls)
    (hn:1≤grand u) (hl:1≤l) (mle:m≤grand u*l)
    (kle:k+1≤l) (dle:d≤l) (dep:depth (6*grand u)≤l) :
    (ls.map (fun v=>billed u v d (blockCount (grand u)) (blockWidth (grand u)) m k)).sum≤
      384*(299060*(grand u*grand u*blockWidth (grand u)*l*l*l)) := by
  obtain ⟨D,E,bs,ts,track,p⟩:=ph.trace
  refine Nat.le_trans (native_chain p track hn d _ _ m k) ?_
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (release_subledger hn hl mle kle dle dep (Nat.mul_le_mul_left _ ?_))
  have h:=ph.bound
  unfold WordRAM.Native.slots
  omega

theorem native_journal {phases:List (List (Invoice F P))} {ans:Option (ParityLayout.Pairs Nat)}
    (j:Journal c0 phases ans)
    (hn:1≤grand u) (hl:1≤l) (mle:m≤grand u*l)
    (kle:k+1≤l) (dle:d≤l) (dep:depth (6*grand u)≤l) :
    (phases.map fun ls=>
      (ls.map (fun v=>billed u v d (blockCount (grand u)) (blockWidth (grand u)) m k)).sum).sum≤
      phases.length*(384*(299060*(grand u*grand u*blockWidth (grand u)*l*l*l))) := by
  induction j with
  | endAt now _ =>
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using native_phase now hn hl mle kle dle dep
  | moreAt now _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (native_phase now hn hl mle kle dle dep) ih)
      (Nat.le_of_eq (Nat.add_comm _ _))

#print axioms native_journal

#print axioms native_chain
#print axioms workspace
end Foreign.Notify
end WordAudit
