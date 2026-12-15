import WordHighWork
import WordColdRows
import WordHighRooted
import WordTurnAccount
import WordRollStrip

namespace WordRAM.Native.Centers.Pad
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

def requests (_ :Bool) : List (Expr×Expr):=[(.zero,.reg .labels),(.zero,.reg .labels),(.zero,.reg .scale)]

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

theorem work (front tail:List Code) (a:Bool) (pc:Small b (front.length+24))
    (room:RoomFor b 3 1 K w 1 1) (cap:Small b (m+n))
    (P:Nat→Store→(Nat→Int)→Prop)
    (step:∀i<n,∀D:File b,D.main .gram=A.main .gram → Control D (m+i) start N i n →
      ∀V M,P i V M → ∃args z v,Feed D (requests a) args ∧ Rule V M (m+i) K 1 args 1 1 z v ∧
        P (i+1) (putAt V (m+i) v) (putAt M (m+i) z))
    (tb:TripleTable J V M (m+i) r w K) (reg:Control J (m+i) start N i n)
    (le:i≤n) (fr:J.main .gram=A.main .gram) (good:P i V M):
    ∃D q V' M',Run C I (front++loopAt a front.length++tail) (atPC σ J front.length)
      (.step (atPC σ D (front.length+25))) q ∧
      q≤12+(n-i)*fee r w (m+n) ∧ TripleTable D V' M' (m+n) r w K ∧
      Control D (m+n) start N n n ∧ D.main .gram=A.main .gram ∧
      Intact V M (m+i) V' M' ∧ P n V' M':=by
  induction le using Nat.decreasingInduction generalizing J V M with
  | self=>
    have done:=branch (C:=C) (I:=I) (σ:=σ) front tail a (pc.down (by omega)) reg (Nat.le_refl _)
    rw [ite_eq_left rfl] at done
    exact ⟨J,12,V,M,.one done,by simp,tb,reg,fr,fun _ _=>⟨rfl,rfl⟩,good⟩
  | of_succ i lt ih=>
    obtain ⟨args,z,v,fd,leg,post⟩:=step i lt J fr reg V M good
    obtain ⟨E,p,run,rate,e,g,hold⟩:=cycleAt (C:=C) (I:=I) (σ:=σ)
      front tail a pc tb reg lt fd leg room (cap.down (by omega))
    rw [Nat.add_assoc] at e g
    obtain ⟨D,q,V',M',u,qb,tb',reg',fr',kept,f⟩:=ih e g (hold.trans fr) post
    have prev:Intact V M (m+i) (putAt V (m+i) v) (putAt M (m+i) z):=
      fun _ h=>⟨before _ _ h,before _ _ h⟩
    refine ⟨D,p+q,V',M',run.append u,?_,tb',reg',fr',prev.trans (by omega) kept,f⟩
    have r' := Nat.le_trans rate (fee_mono (show m+i≤m+n by omega))
    rw [show n-i=n-(i+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    omega

#print axioms work
end WordRAM.Native.Centers.Pad






namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control)
def Padded (base t : Nat) (V:Store) (M:Nat→Int) : Prop :=
  ∀j, j=0 ∨ base≤j ∧ j<base+t → M j=0 ∧ V j=fun _=>0

theorem pad (front tail:List Code) (pc:Small b (front.length+24))
    (room:Linear.RoomFor b 3 1 K w 1 1) (cap:Small b (m+n))
    (tab:TripleTable H V M m r w K) (cfg:Control H m m N 0 n)
    (pos:0<m) (main:M 0=0) (empty:V 0=fun _=>0):
    ∃D q V' M',Run C I (front++Centers.Pad.loopAt false front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+25))) q ∧ q≤Centers.Batch n m r w ∧
      TripleTable D V' M' (m+n) r w K ∧ Control D (m+n) m N n n ∧
      D.main .gram=H.main .gram ∧ Intact V M m V' M' ∧ Padded m n V' M':=by
  refine Centers.Pad.work (A:=H) (i:=0) front tail false pc room cap (Padded m)
    ?_ tab cfg (by omega) rfl (fun j h=>by rw [show j=0 by omega];exact ⟨main,empty⟩)
  intro t lt D _ c V M good
  have zd:Exact D .zero 0:=fun _ _=>⟨_,zero_read,by decide⟩
  have pl:Exact D (.reg .labels) 1:=fun _ h=>⟨_,var_read (h.const c.const).one,by decide⟩
  have mn:Exact D (.reg .scale) (-1):=fun _ h=>⟨_,var_read (h.const c.const).neg,by decide⟩
  have fd:Feed D (Centers.Pad.requests false) [(0,1),(0,1),(0,-1)]:=
    .cons zd pl (.cons zd pl (.cons zd mn .nil))
  refine ⟨_,0,fun _=>0,fd,⟨?_,?_,?_,by simp,by simp,by decide,by decide⟩,?_⟩
  · simp [show 0<m+t by omega]
  · simp [WordGram.row,(good 0 (.inl rfl)).1]
  · simp [combination,(good 0 (.inl rfl)).2]
  intro j hj
  by_cases eq:j=m+t
  · simp [putAt,eq]
  rw [before _ _ (by omega),before _ _ (by omega)]
  exact good j (by omega)
#print axioms pad
end WordRAM.Native.Birth.Cold





namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open WordBootGate (captureAt save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Centers (Control)
def launchPad : List Code := [.lit .scale (-1),.compute false .inner (.add (.reg .old) (.reg .scale)),
   .lit .old 0,.compute false .hit (.reg .labels),.compute false .seen (.reg .labels),
   .lit .labels 1,.capture .outer (.reg 19)]
theorem setUp (front tail:List Code) (pc:Small b (front.length+6))
    (tab:TripleTable H V M (m+1) r w K) (pt:Point H m n s) (room:Small b 66)
    (num:labelAt σ (.reg 19)=N) (sm:Small b N):
    ∃D,Run C I (front++launchPad++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+7))) 17 ∧
      TripleTable D V M (m+1) r w K ∧ Control D (m+1) (m+1) N 0 n ∧ D.main=H.main:=by
  let A:=save H .scale (-1)
  let B:=save A .inner n
  let E:=save B .old 0
  let U:=save E .hit (m+1:Nat)
  let Y:=save U .seen (m+1:Nat)
  let Z:=save Y .labels 1
  let D:=save Z .outer N
  have ent (j:Nat) (hj:j<7):=WordBootCell.embedded front launchPad tail j hj
  have ok (j:Nat) (hj:j<7):=pc.down (show front.length+j≤front.length+6 by omega)
  have neg:Fits b (-1):=by unfold Small at room;unfold Fits;omega
  have t0:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.scale)
    (ok 0 (by decide)) (ent 0 (by decide)) neg
  have dec:Eval A.main A.env (.add (.reg .old) (.reg .scale)) n 3:=by
    rw [show (n:Int)=((n+1:Nat):Int)+ -1 by omega]
    exact .add (var_read (show atReg A.env .old (n+1:Nat) from pt.old)) (var_read (show atReg A.env .scale (-1) from ownEnv H .scale neg)) (pt.old.small.down (by omega))
  have t1:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.inner)
    (ok 1 (by decide)) (ent 1 (by decide)) dec (nat_fits (pt.old.small.down (by omega)))
  have t2:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.old)
    (ok 2 (by decide)) (ent 2 (by decide)) fits_zero
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.hit)
    (ok 3 (by decide)) (ent 3 (by decide)) (var_read pt.count) pt.count.fit
  have t4:=compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.seen)
    (ok 4 (by decide)) (ent 4 (by decide)) (var_read pt.count) pt.count.fit
  have t5:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (dst:=.labels)
    (ok 5 (by decide)) (ent 5 (by decide)) pt.one.fit
  have t6:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.outer) (a:=.reg 19)
    pc (ent 6 (by decide))
  rw [num] at t6
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))),
    ⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,⟨⟨⟨?_,?_,pt.bl,pt.dg,?_,?_⟩,⟨?_,?_,room⟩⟩,?_⟩,rfl⟩
  · exact decode fits_zero
  · exact decode pt.count.fit
  · exact decode (nat_fits (pt.old.small.down (by omega : n≤n+1)))
  · exact decode (nat_fits sm)
  · exact decode pt.one.fit
  · exact decode neg
  exact decode pt.count.fit
#print axioms setUp
end WordRAM.Native.Birth.Cold
