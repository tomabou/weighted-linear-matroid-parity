import WordRollStage
import WordRollSetup
import WordRollPinned
import WordRosterPacked
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}


open WordRAM.Native (Code TripleTable Run Tick)
open WordRAM.Native.Dynamic (Exact)
open WordRAM.Native.Linear (RoomFor)

open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {r width f₀ s N : Nat} {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀} {rev : Bool}
  {ys : Terms Nat} {es : List (Expr×Expr)} {G Y₀ : Native.File b}

open Native.Low32.Salary.Roster (PackedRoll)
open Native.Repack.Active (Directory Published)
open Native.Repack.Active.Batch (Kept)
def revalue (p : Nat) :=
  setup ++ prepare (p+9) ++ publish ++ Native.Repack.Active.Batch.block request (p+66)

theorem revalueLen (p : Nat) : (revalue p).length=88 := by
  unfold revalue
  rw [List.length_append,List.length_append,List.length_append,lenPrepare,
    Native.Repack.Active.Batch.length (show request.length=2 by rfl)];rfl

def bound (n N R width a : Nat) :=
  110+50*(a+1)+toll n N (a+1) R width+72+
    (a*Native.Repack.Active.Batch.rate R width (a+1+n+N+a)+41)

def startAt (H : Harvest F P) (u : Input F P) := remaining H u+1+grand u+cuts H
def finishAt (H : Harvest F P) (u : Input F P) := startAt H u+remaining H u

structure Revalued (c : Cursor sc u) (G E : Native.File b) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (r width K : Nat) : Prop where
  reg : Published E (remaining (contactAt c).x.harvest u) (finishAt (contactAt c).x.harvest u)
  dir : Directory E.main (fun i=>startAt (contactAt c).x.harvest u+i) (axes (after c))
    (finishAt (contactAt c).x.harvest u)
  pages : ∀p,Small b p → p≠13 → p≠14 → ∀i j,Small b j →
    WordRAM.get E.main .gram p i j=WordRAM.get G.main .gram p i j
  raw : Raw sc u (after c).harvest (moved (contactAt c).x.harvest u L)
  slots : ∃V M, TripleTable E V M (finishAt (contactAt c).x.harvest u) r width K ∧
    Slot sc M V dec (finishAt (contactAt c).x.harvest u) 0 0 (fun _=>0) ∧
    ∀i∈axes (after c),Slot sc M V dec (finishAt (contactAt c).x.harvest u)
      (startAt (contactAt c).x.harvest u+i) ((after c).book.p i) (moved (contactAt c).x.harvest u L i)

theorem beginAt (front tail : List Code) (pc : Small b (front.length+8))
    (packed : PackedRoll G J c D L dec V M r width K)
    (zero : Slot sc M V dec m 0 0 (fun _=>0))
    (s66 : Small b 66) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++setup++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+9))) a ∧ a≤110+50*(remaining H u+1) ∧
      Preserves J.main E.main ∧
      StateAt sc u H L dec E (remaining H u+1) (cuts H) 0 0 r width K := by
  let H:=(contactAt c).x.harvest
  have pos : cuts H<remaining H u+1 := by unfold remaining cuts;omega
  obtain ⟨E,a,run,fee,table,rg,dir,keep⟩:=WordRoll.Buckets.boot (C:=C) (I:=I) (σ:=σ)
    (H:=H) (u:=u) front tail pc packed.tab packed.labels packed.width packed.cuts s66 pos
  have val : Meta J.main H u :=⟨packed.controls,packed.mask,packed.tip,packed.size⟩
  exact ⟨E,a,run,fee,keep,rg,⟨_,_,_,table,dir,
    openWallet packed.old ⟨Nat.zero_lt_succ _,zero.main,zero.dig⟩⟩,val.stay keep s66⟩

theorem recover (front tail : List Code) (pc : Small b (front.length+87))
    (job : Job T c L dec b W K width)
    (packed : PackedRoll G J c D L dec V M r width K)
    (zero : Slot sc M V dec m 0 0 (fun _=>0))
    (cap : maxPrice u W≤K)
    (room : RoomFor b 2 1 K width 1 1)
    (size : Small b (finishAt (contactAt c).x.harvest u+1)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++revalue front.length++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+88))) a ∧
      a≤bound (grand u) (cuts H) r width (remaining H u) ∧ Revalued c G E L dec r width K := by
  dsimp only
  let H:=(contactAt c).x.harvest
  let P:=prepare (front.length+9)
  let Q:=Native.Repack.Active.Batch.block request (front.length+66)
  have l0 : (front++setup).length=front.length+9:=by rw [List.length_append];rfl
  have l1 : (front++setup++P).length=front.length+64:=by rw [List.length_append,l0,lenPrepare]
  have l2 : (front++setup++P++publish).length=front.length+66:=by rw [List.length_append,l1];rfl
  obtain ⟨A,q,t0,b0,f0,s⟩:=beginAt (C:=C) (I:=I) (σ:=σ) front (P++publish++Q++tail)
    (pc.down (by omega)) packed zero (pc.down (by omega))
  obtain ⟨B,y,t1,b1,f1,s'⟩:=pass (C:=C) (I:=I) (σ:=σ) (front++setup) (publish++Q++tail)
    (pc.down (by omega)) job s (size.down (by unfold finishAt startAt;omega))
  obtain ⟨R,V₁,M₁,D₁,t2,f2,table,r0,src,limit,prior,installed,z⟩:=stage (C:=C) (I:=I) (σ:=σ)
    (front++setup++P) (Q++tail) (pc.down (by omega)) job s'
  obtain ⟨E,t,V₂,M₂,t3,b3,tab,reg,dir,kept,raw,zer,slots⟩:=writePinned (C:=C) (I:=I) (σ:=σ)
    (front++setup++P++publish) tail (pc.down (by omega)) job.en job.re job.input job.raw
    job.cover cap src limit size room table r0 prior z installed
  rw [l0] at t1
  rw [l1] at t2
  rw [l2] at t3
  simp only [revalue,P,Q,List.append_assoc] at t0 t1 t2 t3 ⊢
  rw [WordRoll.size job.re] at reg tab dir b3 zer slots
  refine ⟨E,_,t0.append (t1.append (t2.append t3)),?_,reg,dir,?_,raw,V₂,M₂,tab,zer,slots⟩
  · unfold startAt at b3;unfold bound;omega
  intro p sp ne13 ne14 i j sj
  rw [kept p sp ne13 i j,f2 _ sp _ _ (.inl ne14) sj,
    f1 _ sp _ _ (.inl ne14) sj,f0 _ sp _ _ (.inl ne14) sj,packed.pages _ sp ne14]

theorem Revalued.keep (e : Revalued c G E L dec r width K) (p : Nat)
    (sp : Small b p) (ne13 : p≠13) (ne14 : p≠14) (i j : Nat) :
    WordRAM.get E.main .gram p i j=WordRAM.get G.main .gram p i j := by
  have t:=e.pages p sp ne13 ne14 i (idx b j).val (idx b j).isLt
  have e' : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
  unfold WordRAM.get at *
  rw [e'] at t;exact t

#print axioms recover
end WordRoll.Buckets
