import WordRollMeter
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

theorem forward (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m (cuts (contactAt c).x.harvest) t t r width K)
    (eq : t+n=grand u) (sm : Small b (m+n)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++block false front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+27))) a ∧
      a≤n*rate r width (cuts H) (m+n)+12 ∧ Preserves J.main E.main ∧
      StateAt sc u H L dec E (m+n) (cuts H) (grand u) (grand u) r width K := by
  dsimp only
  induction n generalizing t m J with
  | zero =>
    have g:=guard (C:=C) (I:=I) (σ:=σ) (rev:=false) front tail (pc.down (by omega)) p.base (by omega)
    rw [ite_eq_left (show todo false t (grand u)=0 by simp [todo];omega)] at g
    exact ⟨J,_,.one g,by omega,.id,by rw [←eq];exact p⟩
  | succ n ih =>
    obtain ⟨A,q,step,fee,f,next⟩:=up (C:=C) (I:=I) (σ:=σ) front tail pc job p (by omega) (sm.down (by omega))
    obtain ⟨E,z,run,bill,s,out⟩:=ih next (by omega) (sm.down (by omega))
    have e:m+1+n=m+(n+1):=by omega
    rw [e] at out bill
    have := Nat.le_trans fee (rateMono (s:=m+(n+1)) (by omega))
    exact ⟨E,_,step.append run,by rw [Nat.succ_mul];omega,f.trans s,out⟩

theorem backward (front tail : List Code) (pc : Small b (front.length+26))
    (job : Job T c L dec b W K width)
    (p : StateAt sc u (contactAt c).x.harvest L dec J m n (grand u) n r width K)
    (le : n≤cuts (contactAt c).x.harvest) (sm : Small b (m+n)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++block true front.length++tail) (atPC σ J front.length)
        (.step (atPC σ E (front.length+27))) a ∧
      a≤n*rate r width (cuts H) (m+n)+12 ∧ Preserves J.main E.main ∧
      StateAt sc u H L dec E (m+n) 0 (grand u) 0 r width K := by
  dsimp only
  induction n generalizing m J with
  | zero =>
    have g:=guard (C:=C) (I:=I) (σ:=σ) (rev:=true) front tail (pc.down (by omega)) p.base (by simp)
    rw [ite_eq_left (show todo true 0 (grand u)=0 by rfl)] at g
    exact ⟨J,_,.one g,by omega,.id,p⟩
  | succ n ih =>
    obtain ⟨A,q,step,fee,f,next⟩:=down (C:=C) (I:=I) (σ:=σ) front tail pc job p le (sm.down (by omega))
    obtain ⟨E,z,run,bill,s,out⟩:=ih next (by omega) (sm.down (by omega))
    have e:m+1+n=m+(n+1):=by omega
    rw [e] at out bill
    have := Nat.le_trans fee (rateMono (s:=m+(n+1)) (by omega))
    exact ⟨E,_,step.append run,by rw [Nat.succ_mul];omega,f.trans s,out⟩

#print axioms forward
#print axioms backward
end WordRoll.Buckets
