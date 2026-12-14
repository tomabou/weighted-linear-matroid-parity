import PortChartGaugeFileRegisters

/-! Issue the exact controller registers, including the physical saved before/after pointers and the distinct zero sentinel. The count is read by scanning descriptor addresses, not supplied as meta-level data. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

def tick := Replay.many 30 4 ;;ₚ block [.inc 32]
def tally := loop (.le 40 30) tick
def init := block [.mov 30 39,.mov 32 42]
def unroll :=
  block [.mov 83 42,.mov 84 32,.mov 85 43,.mov 86 39] ;;ₚ
  block [.mov 87 42,.mov 88 40,.mov 89 39,.mov 90 40,.lit 31 0,.save 43 31]
def stream := (init ;;ₚ tally) ;;ₚ unroll

def fixed (i : Nat) := i≠30 ∧ i≠32
structure Ended (x y : Ctrl F P) (U : Nat) : Prop where
  next : y.index 32=U
  keep : ∀i,fixed i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem All.move (p : All x n R V d) (f : ∀i,37≤i → i≤43 → y.index i=x.index i) :
    All y n R V d :=
  ⟨p.toInputRegs.move (fun _ l r=>f _ l (by omega)),(f _ (by decide) (by decide)).trans p.out,
    (f _ (by decide) (by decide)).trans p.null⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem tallyRun (sc : Scalars P) (u : Input F P)
    (a : x.index 30=D) (b : x.index 40=D+4*d) (h : x.index 32=U) :
    ∃y,Runs sc u tally x y (7*d+1) ∧ Ended x y (U+d) := by
  induction d generalizing x D U with
  | zero=>
    have t : test x (.le 40 30):=by rw [test,a,b];omega
    exact ⟨x,(Runs.stop sc u t tick).mono (by decide),h,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ d ih=>
    have t : ¬test x (.le 40 30):=by rw [test,a,b];omega
    let v:=setI x 30 (x.index 30+4)
    let z:=setI v 32 (v.index 32+1)
    have p : Runs sc u tick x z 5:=(Replay.manyRun sc u x 30 4).seq (straight sc u v [.inc 32])
    have k (i : Nat) (e : fixed i) : z.index i=x.index i := by
      unfold z v;rw [set_ne _ _ e.2,set_ne _ _ e.1]
    obtain ⟨y,r,f⟩:=ih (x:=z) (D:=D+4) (U:=U+1)
      (by unfold z v;rw [set_ne _ _ (by decide),set_eq,a])
      (by rw [k _ (by unfold fixed;decide),b];omega)
      (by unfold z v;rw [set_eq,set_ne _ _ (by decide),h])
    exact ⟨y,(Runs.again t p r).mono (by omega),by rw [f.next];omega,
      fun _ i=>(f.keep _ i).trans (k _ i),f.field,f.val,f.res⟩

theorem unrollRun (sc : Scalars P) (u : Input F P)
    (p : All x n R V d) (g : x.index 32=out R (physical n)+d)
    (s : 64≤physical n) :
    ∃y,Runs sc u unroll x y 10 ∧ Preserved x y R V (physical n) d ∧
      Registers y (physical n) R V d ∧ Inputs y n R V d := by
  let a : List Atom:=[.mov 83 42,.mov 84 32,.mov 85 43,.mov 86 39]
  let b : List Atom:=[.mov 87 42,.mov 88 40,.mov 89 39,.mov 90 40,.lit 31 0,.save 43 31]
  let z:=after sc x a
  let y:=after sc z b
  have f : Runs sc u unroll x y 10:=(straight sc u x a).seq (straight sc u z b)
  have lo : 90<x.index 43:=by rw [p.null];unfold zeroCell;omega
  have saved : y=setI (after sc z [.mov 87 42,.mov 88 40,.mov 89 39,.mov 90 40,.lit 31 0])
      (x.index 43) 0:=rfl
  have keep (i : Nat) (e : clearOf R V (physical n) d i) : y.index i=x.index i := by
    have r:=e.1
    have l : i≠x.index 43:=by rw [p.null];exact e.2.1
    rw [saved,set_ne _ _ l]
    simp only [z,a,after,act]
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,f,⟨keep,rfl,rfl,rfl⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,p.toInputRegs.move ?_⟩
  all_goals try rw [saved]
  · rw [set_ne _ _ (by omega)];exact p.out
  · rw [set_ne _ _ (by omega)];exact g
  · rw [set_ne _ _ (by omega)];exact p.null
  · rw [set_ne _ _ (by omega)];exact p.start
  · rw [set_ne _ _ (by omega)];exact p.out
  · rw [set_ne _ _ (by omega)];exact p.stop
  · rw [set_ne _ _ (by omega)];exact p.start
  · rw [set_ne _ _ (by omega)];exact p.stop
  · rw [p.null,set_eq]
  intro i l r
  rw [set_ne _ _ (by omega)]
  simp only [z,a,after,act]
  repeat rw [set_ne _ _ (by omega)]

theorem streamRun (sc : Scalars P) (u : Input F P) (p : All x n R V d)
    (s : 64≤physical n) :
    ∃y,Runs sc u stream x y (7*d+13) ∧ Preserved x y R V (physical n) d ∧
      Registers y (physical n) R V d ∧ Inputs y n R V d := by
  let v:=after sc x [.mov 30 39,.mov 32 42]
  have r : Runs sc u init x v 2:=straight sc u x _
  obtain ⟨m,b,f⟩:=tallyRun sc u (x:=v) p.start p.stop p.out
  have k (i : Nat) (e : fixed i) : m.index i=x.index i:=by
    rw [f.keep _ e]
    simp only [v,after,act];rw [set_ne _ _ e.2,set_ne _ _ e.1]
  obtain ⟨y,e,q,h,input⟩:=unrollRun sc u (p.move (fun _ l h=>k _ (by unfold fixed;omega))) f.next s
  have eq : Preserved x m R V (physical n) d :=
    ⟨fun _ e=>k _ (by have :=e.1;unfold fixed;omega),f.field,f.val,f.res⟩
  have all:=eq.trans q
  exact ⟨y,((r.seq b).seq e).mono (by omega),all,h,input⟩

#print axioms streamRun

end Repair

end Files
end Yard
end Trim
end PortGauge
