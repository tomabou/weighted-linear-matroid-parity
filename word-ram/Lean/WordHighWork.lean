import WordHighCycle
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

def Intact (V:Store) (M:Nat→Int) (m:Nat) (V':Store) (M':Nat→Int) :=
  ∀i<m,V' i=V i ∧ M' i=M i

variable {V' : Store} {M' : Nat→Int} {l:Nat}

theorem Intact.trans {V₁:Store} {M₁:Nat→Int} (e:Intact V M m V' M') (le:m≤n)
    (f:Intact V' M' n V₁ M₁) : Intact V M m V₁ M₁ :=
  fun i hi=>⟨(f i (by omega)).1.trans (e i hi).1,(f i (by omega)).2.trans (e i hi).2⟩

theorem Intact.live (e:Intact V M m V' M') (le:m≤n) (p:Resident sc (Ground u) V M dec m i X):
    Resident sc (Ground u) V' M' dec n i X:=
  ⟨Nat.lt_of_lt_of_le p.live le,by rw [(e _ p.live).2];exact p.main,by rw [(e _ p.live).1];exact p.aux⟩

theorem Intact.label (e:Intact V M m V' M') (le:m≤n) (p:Label sc (Ground u) V M dec m i X):
    Label sc (Ground u) V' M' dec n i X:=⟨e.live le p.toResident,p.pos⟩

theorem Intact.row {d:Int} (e:Intact V M m V' M') (le:m≤n) (p:Row sc u V M dec m i X d):
    Row sc u V' M' dec n i X d:=⟨e.live le p.data,p.tiny⟩

theorem Stock.keep (s:Stock sc u x V M dec m base start t) (e:Intact V M m V' M') (le:m≤n) :
    Stock sc u x V' M' dec n base start t :=
  ⟨e.row le s.zero,fun _ h=>e.label le (s.raw _ h),fun _ h=>e.row le (s.rows _ h)⟩

theorem Stock.next (s:Stock sc u x V M dec m base start t) (a:Ready sc u x)
    (mt:t<x.book.cs.length) (eq:m=start+t)
    (e:Intact V M m V' M') (p:Label sc (Ground u) V' M' dec (m+1) m (sliceRow x.book t)) :
    Stock sc u x V' M' dec (m+1) base start (t+1):=by
  have q:=s.keep e (Nat.le_succ m)
  refine ⟨q.zero,q.raw,?_⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact q.rows _ lt
  rw [←eq];exact ⟨p.toResident,tinyRow a (key_mem mt)⟩

theorem fee_mono (le:m≤n):fee r w m≤fee r w n:=by
  have x:=WordRoll.Buckets.rateMono (r:=r) (width:=w) (N:=0) le
  unfold WordRoll.Buckets.rate at x;unfold fee;omega

def Batch (n m r w:Nat):=12+n*fee r w (m+n)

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
end WordRAM.Native.Centers
