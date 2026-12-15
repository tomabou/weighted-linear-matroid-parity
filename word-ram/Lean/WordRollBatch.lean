import WordRollFeed
import WordGaugeClone
import WordRepackBatch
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

def Prior (sc : Scalars P) (H : Harvest F P) (u : Input F P) (L : Nat→Nat→Int)
    (M : Nat→Int) (V : Store) (dec : Coord→Option Nat) (m : Nat) :=
  ∀i<remaining H u,Slot sc M V dec m (i+1) (H.ledger.p (previous H u i)) (L (previous H u i))

structure Image (sc : Scalars P) (H : Harvest F P) (u : Input F P) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (D : Nat→Nat) (m : Nat) (V : Store) (M : Nat→Int) (i : Nat) : Prop where
  pending : Prior sc H u L M V dec (m+i)
  installed : Installed sc H M V dec (m+i) D
  stored : ∀j<i,Slot sc M V dec (m+i) (m+j) ((accounts H u).p j) (moved H u L j)

theorem extend (slot : Slot sc M V dec m a X f) (z : Int) (v : Coord→Int) :
    Slot sc (putAt M m z) (putAt V m v) dec (m+1) a X f := by
  refine ⟨Nat.lt_succ_of_lt slot.live,?_,?_⟩
  · rw [before _ _ slot.live];exact slot.main
  rw [before _ _ slot.live];exact slot.dig

theorem advance (p : Image sc H u L dec D m V M i)
    (out : Slot sc (putAt M (m+i) z) (putAt V (m+i) v) dec (m+i+1) (m+i)
      ((accounts H u).p i) (moved H u L i)) :
    Image sc H u L dec D m (putAt V (m+i) v) (putAt M (m+i) z) (i+1) := by
  refine ⟨fun _ l=>extend (p.pending _ l) z v,
    ⟨p.installed.1,by omega,fun _ l=>extend (p.installed.2.2 _ l) z v⟩,?_⟩
  intro j mj
  by_cases eq:j=i
  · subst j;exact out
  exact extend (p.stored j (by omega)) _ _

theorem saved (p : Peripherals h H u D) (eq : Kept h g) (small : Small b 66) :
    Peripherals g H u D := by
  have p6:=eq 6 (small.down (by decide)) (by decide)
  have p4:=eq 4 (small.down (by decide)) (by decide)
  have p14:=eq 14 (small.down (by decide)) (by decide)
  exact ⟨⟨fun i hi=>(p6 _ _).trans (p.controls.mark _ hi),
    fun i hi=>(p6 _ _).trans (p.controls.turn _ hi),
    fun i hi=>(p6 _ _).trans (p.controls.shift _ hi)⟩,
    fun j mj i mi=>(p4 _ _).trans (p.mask _ mj _ mi),fun j mj=>(p14 _ _).trans (p.loc _ mj),p.zero⟩

theorem size (re : Reach T sc u (after c)) :
    (axes (after c)).length=remaining (contactAt c).x.harvest u := by
  have ready:=re.authorized.1
  have len := (Compact.Indexed.station ready.state.mounted.st ready.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at len
  have cut : (after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length := List.length_map _
  unfold axes remaining;omega

theorem plan (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (cover : Covers dec (grand u)) (cap : maxPrice u W ≤ K)
    (src : Peripherals h (contactAt c).x.harvest u D)
    (limit : WordRAM.get h .gram 14 0 0=remaining (contactAt c).x.harvest u)
    (small : Small b (m+remaining (contactAt c).x.harvest u+1))
    (safe : RoomFor b 2 1 K width 1 1) :
    Native.Repack.Active.Batch.Plan h request
      (Image sc (contactAt c).x.harvest u L dec D m) m (remaining (contactAt c).x.harvest u) width K := by
  refine ⟨rfl,limit,small,safe,?_⟩
  intro i hi V M p J keep reg
  have key := feed reg.fixed reg.src hi (saved src keep reg.fixed.space)
  have live := (dense re.authorized.1 (renew c) i).mpr (by rw [size re];exact hi)
  have q := (WordSize.localBound en.big en.even en.legal input re).1.raw _ live
  obtain ⟨z,law,slot⟩ := resetRule en (cycle c).1.restart raw cover
    (p.pending _ hi) p.installed hi (q.mono cap)
  exact ⟨_,z,_,key,law,advance p slot⟩

theorem write (front tail : List Native.Code) (pc : Small b (front.length+21))
    (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (cover : Covers dec (grand u)) (cap : maxPrice u W ≤ K)
    (src : Peripherals J.main (contactAt c).x.harvest u D)
    (limit : WordRAM.get J.main .gram 14 0 0=remaining (contactAt c).x.harvest u)
    (small : Small b (m+remaining (contactAt c).x.harvest u+1))
    (safe : RoomFor b 2 1 K width 1 1)
    (tab : TripleTable J V M m r width K) (reg : Published J 0 m)
    (pr : Prior sc (contactAt c).x.harvest u L M V dec m)
    (dir : Installed sc (contactAt c).x.harvest M V dec m D) :
    let n := (axes (after c)).length
    let tags := moved (contactAt c).x.harvest u L
    ∃E q V' M', Run C I (front++block request front.length++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+22))) q ∧ q≤n*rate r width (m+n)+41 ∧
      TripleTable E V' M' (m+n) r width K ∧ Published E n (m+n) ∧
      Directory E.main (fun i=>m+i) (axes (after c)) (m+n) ∧ Kept J.main E.main ∧
      Raw sc u (after c).harvest tags ∧
      ∀i∈axes (after c),Slot sc M' V' dec (m+n) (m+i) ((after c).book.p i) (tags i) := by
  let n := remaining (contactAt c).x.harvest u
  have work := plan en re input raw cover cap src limit small safe
  have entry : At J.main J (Image sc (contactAt c).x.harvest u L dec D m) m 0 r width K :=
    ⟨⟨V,M,tab,pr,dir,fun _ lt=>by omega⟩,reg,
      ⟨dir.2.1,by simp,by simp,by simp⟩,fun _ _ _ _ _=>rfl⟩
  obtain ⟨E,q,exec,fee,done⟩:=Native.Repack.Active.Batch.finish (C:=C) (I:=I) (σ:=σ)
    front tail pc work entry n (Nat.zero_add _)
  obtain ⟨Z,B,table,R⟩:=done.rows
  have valid (i : Nat) (mi : i∈axes (after c)) : i<n :=
    by have p := (dense re.authorized.1 (renew c) i).mp mi;rw [size re] at p;exact p
  dsimp only
  rw [size re]
  exact ⟨E,q,Z,B,exec,fee,table,done.reg,done.dir.trim
      (fun _ mi=>List.mem_range.mpr (valid _ mi)),done.frame,reprice en re raw,
      fun i mi=>R.stored _ (valid i mi)⟩

#print axioms write
end WordRoll
