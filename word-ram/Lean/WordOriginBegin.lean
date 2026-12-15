import WordOriginPack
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

def shiftStart (H : Harvest F P) (u : Input F P) := remaining H u+2+grand u+cuts H
def shiftEnd (H : Harvest F P) (u : Input F P) := shiftStart H u+remaining H u

def rateO (n N R width a : Nat) :=
  110+50*(a+2)+toll n N (a+2) R width+72+
    (a*Native.Repack.Active.Batch.rate R width (a+2+n+N+a)+41)
def freeO (n N R width a : Nat) := Native.Repack.Strip.fee R width (a+2)+rateO n N R width a
structure ReadyO (ot : Nat→Int) (c : Cursor sc u) (G E : Native.File b) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (r width K : Nat) : Prop where
  reg : Published E (remaining (contactAt c).x.harvest u) (shiftEnd (contactAt c).x.harvest u)
  dir : Directory E.main (fun i=>shiftStart (contactAt c).x.harvest u+i) (axes (after c))
    (shiftEnd (contactAt c).x.harvest u)
  pages : ∀p,Small b p → p≠13 → p≠14 → ∀i j,Small b j →
    WordRAM.get E.main .gram p i j=WordRAM.get G.main .gram p i j
  raw : Raw sc u (after c).harvest (moved (contactAt c).x.harvest u L)
  slots : ∃V M, TripleTable E V M (shiftEnd (contactAt c).x.harvest u) r width K ∧
    Slot sc M V dec (shiftEnd (contactAt c).x.harvest u) 0 0 (fun _=>0) ∧
    Slot sc M V dec (shiftEnd (contactAt c).x.harvest u) (remaining (contactAt c).x.harvest u+1)
      (contactAt c).x.line.desk.s.origin ot ∧
    ∀i∈axes (after c),Slot sc M V dec (shiftEnd (contactAt c).x.harvest u)
      (shiftStart (contactAt c).x.harvest u+i) ((after c).book.p i) (moved (contactAt c).x.harvest u L i)


theorem beginO (front tail : List Code) (pc : Small b (front.length+10))
    (p : PackedO G J c L ot dec r width K) (s66 : Small b 66) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++(Native.Repack.Strip.code++setup)++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+11))) a ∧
      a≤Native.Repack.Strip.fee r width (remaining H u+2)+(110+50*(remaining H u+2)) ∧
      Preserves J.main E.main ∧
      ThreadAt ot sc u H L dec E (remaining H u+2) (cuts H) 0 0 r width K :=by
  dsimp only
  let H:=(contactAt c).x.harvest
  obtain ⟨V,M,tab,prior,origin⟩:=p.data
  obtain ⟨A,t,data,eq,keep⟩:=Native.Repack.Strip.two (C:=C) (I:=I) (σ:=σ)
    front (setup++tail) (pc.down (by omega)) tab p.labels
  have a (j i k : Nat) : WordRAM.get A.main .gram j i k=WordRAM.get J.main .gram j i k:=by
    unfold WordRAM.get;rw [keep.keep]
  have len : (front++Native.Repack.Strip.code).length=front.length+2:=by rw [List.length_append];rfl
  have pos : cuts H<remaining H u+2:=by unfold remaining cuts;omega
  obtain ⟨E,z,run,fee,tb,reg,dir,f⟩:=boot (C:=C) (I:=I) (σ:=σ) (H:=H)
    (front++Native.Repack.Strip.code) tail (pc.down (by omega)) data (eq ▸ p.labels)
    ((a _ _ _).trans p.width) ((a _ _ _).trans p.cuts) s66 pos
  have hold : Preserves J.main E.main:=fun _ sp _ _ o sk=>(f _ sp _ _ o sk).trans (a _ _ _)
  have zero : Slot sc (blank M) (blank V) dec (remaining H u+2) 0 0 (fun _=>0):=by
    refine ⟨by omega,(mainAxis sc).zero,?_⟩
    intro i;cases v:dec i <;>rfl
  rw [len] at run
  simp only [List.append_assoc] at run t ⊢
  exact ⟨E,_,t.append run,Nat.add_le_add (Nat.le_refl _) fee,hold,reg,⟨_,_,_,tb,dir,
    openWallet (fun i mi=>⟨(prior i mi).live,(prior i mi).main,(prior i mi).dig⟩) zero,
    origin.live,origin.main,origin.dig⟩,p.tally.stay hold s66⟩

#print axioms beginO
end WordRoll.Buckets

