import WordOriginBegin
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

open Native.Repack.Strip (blank)
open Native.Low32.Salary.Roster (PackedO)
variable {ot : Nat→Int}

theorem recoverO (front tail : List Code) (pc : Small b (front.length+89))
    (job : Job T c L dec b W K width)
    (packed : PackedO G J c L ot dec r width K)
    (cap : maxPrice u W≤K)
    (room : RoomFor b 2 1 K width 1 1)
    (size : Small b (shiftEnd (contactAt c).x.harvest u+1)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++revalueFree front.length++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+90))) a ∧
      a≤freeO (grand u) (cuts H) r width (remaining H u) ∧ ReadyO ot c G E L dec r width K := by
  dsimp only
  let H:=(contactAt c).x.harvest
  let P:=prepare (front.length+11)
  let Q:=Native.Repack.Active.Batch.block request (front.length+68)
  have l0 : (front++(Native.Repack.Strip.code++setup)).length=front.length+11:=by rw [List.length_append];rfl
  have l1 : (front++(Native.Repack.Strip.code++setup)++P).length=front.length+66:=by rw [List.length_append,l0,lenPrepare]
  have l2 : (front++(Native.Repack.Strip.code++setup)++P++publish).length=front.length+68:=by rw [List.length_append,l1];rfl
  obtain ⟨A,q,t0,b0,f0,s⟩:=beginO (C:=C) (I:=I) (σ:=σ) front (P++publish++Q++tail)
    (pc.down (by omega)) packed (pc.down (by omega))
  obtain ⟨B,y,t1,b1,f1,s'⟩:=passO (C:=C) (I:=I) (σ:=σ) (front++(Native.Repack.Strip.code++setup)) (publish++Q++tail)
    (pc.down (by omega)) job s (size.down (by unfold shiftEnd shiftStart;omega))
  obtain ⟨R,V₁,M₁,D₁,t2,f2,table,r0,src,limit,prior,installed,z,org⟩:=stageO (C:=C) (I:=I) (σ:=σ)
    (front++(Native.Repack.Strip.code++setup)++P) (Q++tail) (pc.down (by omega)) job s'
  obtain ⟨E,t,V₂,M₂,t3,b3,tab,reg,dir,kept,raw,zer,oc,slots⟩:=writeBoth (C:=C) (I:=I) (σ:=σ)
    (front++(Native.Repack.Strip.code++setup)++P++publish) tail (pc.down (by omega)) job.en job.re job.input job.raw
    job.cover cap src limit size room table r0 prior org z installed
  rw [l0] at t1
  rw [l1] at t2
  rw [l2] at t3
  simp only [revalueFree,revalue,P,Q,List.append_assoc] at t0 t1 t2 t3 ⊢
  rw [WordRoll.size job.re] at reg tab dir b3 zer oc slots
  refine ⟨E,_,t0.append (t1.append (t2.append t3)),?_,reg,dir,?_,raw,V₂,M₂,tab,zer,oc,slots⟩
  · unfold shiftStart at b3;unfold freeO rateO;omega
  intro p sp ne13 ne14 i j sj
  rw [kept p sp ne13 i j,f2 _ sp _ _ (.inl ne14) sj,
    f1 _ sp _ _ (.inl ne14) sj,f0 _ sp _ _ (.inl ne14) sj,packed.pages _ sp ne14]

theorem ReadyO.keep (e : ReadyO ot c G E L dec r width K) (p : Nat)
    (sp : Small b p) (ne13 : p≠13) (ne14 : p≠14) (i j : Nat) :
    WordRAM.get E.main .gram p i j=WordRAM.get G.main .gram p i j := by
  have t:=e.pages p sp ne13 ne14 i (idx b j).val (idx b j).isLt
  have e' : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
  unfold WordRAM.get at *
  rw [e'] at t;exact t

#print axioms recoverO
end WordRoll.Buckets

