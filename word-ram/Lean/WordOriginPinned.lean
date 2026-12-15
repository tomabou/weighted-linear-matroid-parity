import WordRosterOrigin
namespace WordRoll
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


open WordRAM.Native.Low32.Salary.Carry (remaining Controls)
open WordRAM.Native.Low32.Chrono (dense)
open WordRAM.Native (TripleTable Run File)
open WordRAM.Native.Repack.Active (Published Directory)
open WordRAM.Native.Repack.Active.Batch (Kept At block rate)
open WordRAM.Native.Linear (RoomFor)
open WordRAM.Native.Stitch (before)
open WordBootAuxCPU (atPC)
variable {r width f₀ : Nat} {h g : Mem b} {J : File b}
  {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀}


variable {ot : Nat→Int}

def PinnedO (ot : Nat→Int) (sc : Scalars P) (H : Harvest F P) (u : Input F P) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (D : Nat→Nat) (m : Nat) (V : Store) (M : Nat→Int) (i : Nat) :=
  Image sc H u L dec D m V M i ∧ Slot sc M V dec (m+i) 0 0 (fun _=>0) ∧
  Slot sc M V dec (m+i) (remaining H u+1) H.front.desk.s.origin ot

theorem writeBoth (front tail : List Native.Code) (pc : Small b (front.length+21))
    (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (cover : Covers dec (grand u)) (cap : maxPrice u W ≤ K)
    (src : Peripherals J.main (contactAt c).x.harvest u D)
    (limit : WordRAM.get J.main .gram 14 0 0=remaining (contactAt c).x.harvest u)
    (small : Small b (m+remaining (contactAt c).x.harvest u+1))
    (safe : RoomFor b 2 1 K width 1 1)
    (tab : TripleTable J V M m r width K) (reg : Published J 0 m)
    (pr : Prior sc (contactAt c).x.harvest u L M V dec m)
    (org : Slot sc M V dec m (remaining (contactAt c).x.harvest u+1) (contactAt c).x.line.desk.s.origin ot)
    (zero : Slot sc M V dec m 0 0 (fun _=>0))
    (dir : Installed sc (contactAt c).x.harvest M V dec m D) :
    let n := (axes (after c)).length
    let tags := moved (contactAt c).x.harvest u L
    ∃E q V' M', Run C I (front++block request front.length++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+22))) q ∧ q≤n*rate r width (m+n)+41 ∧
      TripleTable E V' M' (m+n) r width K ∧ Published E n (m+n) ∧
      Directory E.main (fun i=>m+i) (axes (after c)) (m+n) ∧ Kept J.main E.main ∧
      Raw sc u (after c).harvest tags ∧ Slot sc M' V' dec (m+n) 0 0 (fun _=>0) ∧
      Slot sc M' V' dec (m+n) (remaining (contactAt c).x.harvest u+1) (contactAt c).x.line.desk.s.origin ot ∧
      ∀i∈axes (after c),Slot sc M' V' dec (m+n) (m+i) ((after c).book.p i) (tags i) := by
  let n := remaining (contactAt c).x.harvest u
  have law := plan en re input raw cover cap src limit small safe
  have work : Native.Repack.Active.Batch.Plan J.main request (PinnedO ot sc (contactAt c).x.harvest u L dec D m) m n width K := by
    refine ⟨law.len,law.bound,law.size,law.room,?_⟩
    intro i mi V M p A h g
    obtain ⟨ys,z,v,feed,rule,out⟩:=law.valid i mi V M p.1 A h g
    exact ⟨ys,z,v,feed,rule,out,extend p.2.1 _ _,extend p.2.2 _ _⟩
  have entry : At J.main J (PinnedO ot sc (contactAt c).x.harvest u L dec D m) m 0 r width K :=
    ⟨⟨V,M,tab,⟨pr,dir,fun _ lt=>by omega⟩,zero,org⟩,reg,
      ⟨dir.2.1,by simp,by simp,by simp⟩,fun _ _ _ _ _=>rfl⟩
  obtain ⟨E,q,exec,fee,done⟩:=Native.Repack.Active.Batch.finish (C:=C) (I:=I) (σ:=σ)
    front tail pc work entry n (Nat.zero_add _)
  obtain ⟨Z,B,table,R⟩:=done.rows
  have valid (i : Nat) (mi : i∈axes (after c)) : i<n :=
    by have p := (dense re.authorized.1 (renew c) i).mp mi;rw [size re] at p;exact p
  dsimp only
  rw [size re]
  exact ⟨E,q,Z,B,exec,fee,table,done.reg,done.dir.trim
      (fun _ mi=>List.mem_range.mpr (valid _ mi)),done.frame,reprice en re raw,R.2.1,R.2.2,
      fun i mi=>R.1.stored _ (valid i mi)⟩

#print axioms writeBoth
end WordRoll

