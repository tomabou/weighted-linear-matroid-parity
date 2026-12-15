import WordHighFeed
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

open WordRoll.Buckets (ReadyAt Core expression walk nextReg)
open WordBootAuxCPU (jumpAt)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {J:File b} {v:Coord→Int} {args:Terms Nat} {dest:Nat}

def back (dest:Nat):List Code:=
  [.lit .labels 1,.lit .scale (-1),.compute false .hit (.add (.reg .hit) (.reg .labels)),
    .compute false .old (nextReg false),.ordinary (.jump dest)]

def gate (dest:Nat):List Code:=[.branch (WordRoll.Buckets.test false) (.reg .labels) (dest+25)]

def loopAt (a:Bool) (dest:Nat) := gate dest ++ Dynamic.text (requests a) 1 1 ++ back dest

theorem len (a:Bool): (requests a).length=3:=by cases a <;>rfl

theorem count (a:Bool): (Dynamic.text (requests a) 1 1).length=19:=by
  unfold Dynamic.text
  rw [List.length_append,Dynamic.len,len];rfl

theorem length (a:Bool) (dest:Nat) : (loopAt a dest).length=25:=by
  unfold loopAt;rw [List.length_append,List.length_append,count];rfl

theorem branch (front tail:List Code) (a:Bool) (fit:Small b front.length)
    (reg:Control J m start N i n) (le:i≤n):
    Tick C I (front++loopAt a front.length++tail) (atPC σ J front.length)
      (.step (atPC σ J (if i=n then front.length+25 else front.length+1))) 12:=by
  let val:=(↑(n-i:Nat):Int)+ -1
  have t:Tick C I (front++loopAt a front.length++tail) (atPC σ J front.length)
      (chosen (go σ front.length) J val 1 (front.length+25)) 12:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ front.length) J ((front++loopAt a front.length++tail).getD (idx b front.length).val _) _ _
    have e:=WordBootCell.embedded front (loopAt a front.length) tail 0 (by rw [length];decide)
    rw [Nat.add_zero] at e
    rw [idx_eq fit,e]
    exact .branch (expression (rev:=false) reg.toReadyAt (fun _=>le)) (var_read reg.const.one)
  have eq:chosen (go σ front.length) J val 1 (front.length+25)=
      .step (atPC σ J (if i=n then front.length+25 else front.length+1)):=by
    have eq:val<0 ↔ i=n:=by unfold val;omega
    unfold chosen atPC Ordinary.next go
    rw [idx_eq fit]
    by_cases h:i=n <;>simp [eq,h]
  rwa [eq] at t

theorem commit (front tail:List Code) (pc:Small b (front.length+4)) (dest:Nat)
    (tb:TripleTable J V M (m+1) r w K) (s:Core J m i n N) (seen:atReg J.env .seen start)
    (room:Small b 66) (sm:Small b (m+1)) (si:Small b (i+1)):
    ∃E,Run C I (front++back dest++tail) (atPC σ J front.length)
      (.step (atPC σ E dest)) 13 ∧ TripleTable E V M (m+1) r w K ∧
      Control E (m+1) start N (i+1) n ∧ E.main=J.main ∧ E.aux=J.aux:=by
  let A:=save J .labels 1
  let B:=save A .scale (-1)
  let Y:=save B .hit (m+1:Nat)
  let E:=save Y .old (i+1:Nat)
  have ent (k:Nat) (hk:k<5):=WordBootCell.embedded front (back dest) tail k hk
  have ok (k:Nat) (hk:k<5):=pc.down (show front.length+k≤front.length+4 by omega)
  have f1:Fits b 1:=room.down (by decide)
  have fm:Fits b (-1):=room.down (by decide)
  have t0:=litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.labels) (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale) (ok 1 (by decide)) (ent 1 (by decide)) fm
  have cc:Const B.env:=⟨ownEnv J .labels f1,ownEnv A .scale fm,room⟩
  have inc:Eval B.main B.env (.add (.reg .hit) (.reg .labels)) (m+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg B.env .hit m from s.dst)) (var_read cc.one) (sm.down (by omega))
  have step:Eval Y.main Y.env (nextReg false) (i+1:Nat) 3:=
    walk ⟨cc.one,cc.neg,room⟩ s.src (by rfl) si
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.hit) (ok 2 (by decide)) (ent 2 (by decide)) inc inc.fits
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.old) (ok 3 (by decide)) (ent 3 (by decide)) step step.fits
  have t4:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dest:=dest) pc (ent 4 (by decide))
  exact ⟨E,.more t0 (.more t1 (.more t2 (.more t3 (.one t4)))),
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,
    ⟨⟨⟨ownEnv Y .old step.fits,ownEnv B .hit inc.fits,s.blk,s.dig,s.count,s.top⟩,
      cc.one,cc.neg,room⟩,seen⟩,rfl,rfl⟩

def fee (r w m:Nat) := 2126 + Dynamic.fee r w m 3

theorem cycleAt (front tail:List Code) (a:Bool) (pc:Small b (front.length+24))
    (tb:TripleTable J V M m r w K) (reg:Control J m start N i n) (lt:i<n)
    (feed:Feed J (requests a) args) (rule:Rule V M m K 1 args 1 1 z v)
    (room:RoomFor b 3 1 K w 1 1) (sm:Small b (m+1)):
    ∃E q, Run C I (front++loopAt a front.length++tail) (atPC σ J front.length)
      (.step (atPC σ E front.length)) q ∧ q≤fee r w m ∧
      TripleTable E (putAt V m v) (putAt M m z) (m+1) r w K ∧
      Control E (m+1) start N (i+1) n ∧ E.main .gram=J.main .gram:=by
  let gate₀:=gate front.length
  let src:=Dynamic.text (requests a) 1 1
  have h₀:(front++gate₀).length=front.length+1:=by rw [List.length_append];rfl
  have h₁:(front++gate₀++src).length=front.length+20:=by rw [List.length_append,h₀,count]
  have t0:=branch (C:=C) (I:=I) (σ:=σ) front tail a (pc.down (by omega)) reg (by omega)
  rw [ite_eq_right (show i≠n by omega)] at t0
  have ly:args.length=3:=feed.len.symm.trans (len a)
  obtain ⟨P,y,t1,price,tab',eq,_,env⟩:=Dynamic.update (C:=C) (I:=I) (σ:=σ) (front++gate₀)
    (back front.length++tail) (pc.down (by rw [h₀,len];omega)) tb rule
    (by rw [ly];exact room) reg.dst reg.blk reg.dig reg.const (by omega) feed
  have v0 : Core P m i n N :=
    ⟨(env .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.src,
    (env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.dst,
    (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.blk,
    (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.dig,
    (env .inner (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.count,
    (env .outer (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.top⟩
  have see:atReg P.env .seen start:=(env .seen (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.beginAt
  obtain ⟨E,t2,e,l,s,_⟩:=commit (C:=C) (I:=I) (σ:=σ) (front++gate₀++src) tail
    (pc.down (by rw [h₁])) front.length tab' v0 see reg.const.space sm (reg.count.small.down lt)
  rw [h₀,count] at t1
  rw [h₁] at t2
  simp only [loopAt,src,gate₀,List.append_assoc] at t0 t1 t2 ⊢
  exact ⟨E,_,.more t0 (t1.append t2),by rw [ly] at price;unfold fee;omega,e,l,by rw [s];exact eq⟩
#print axioms cycleAt
end WordRAM.Native.Centers
