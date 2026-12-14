import PortChartGaugeYardDouble

/-! The inactive dense link positions are initialized explicitly. Mode false uses the all-zero policy, mode true copies the old dormant link bank pointed to by the last control word. -/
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

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

open PortChart.Replay (many manyRun)

def originAt (copy : Bool) (x : Ctrl F P) (Z T : Nat) :=
  if copy then x.index (Z+17) else T

structure Dormant (copy : Bool) (x : Ctrl F P) (w : Books P) (T N n Z : Nat) : Prop where
  lo : 49≤originAt copy x Z T
  hi : originAt copy x Z T≤T
  off : ∀j,j+n<N/2 → j∉w.cs →
    (bit x copy (originAt copy x Z T) (2*j),bit x copy (originAt copy x Z T) (2*j+1))=w.link j
  room : ∀j,j+n<N/2 → (w.link j).1<N ∧ (w.link j).2<N

theorem Dormant.empty (lo : 49≤T)
    (off : ∀j,j+n<N/2 → j∉w₀.cs → w₀.link j=(0,0))
    (room : ∀j,j+n<N/2 → (w₀.link j).1<N ∧ (w₀.link j).2<N) :
    Dormant false x w₀ T N n Z :=
  ⟨lo,Nat.le_refl _,fun j m h=>(off j m h).symm,room⟩

theorem Dormant.keep (v : Dormant copy x w₀ T N n Z) (z : 49≤Z) (l : Z+17<T)
    (ix : ∀j,49≤j → j<T+N → y.index j=x.index j) :
    Dormant copy y w₀ T N n Z := by
  have e : originAt copy y Z T=originAt copy x Z T:=by unfold originAt;rw [ix _ (by omega) (by omega)]
  refine ⟨by rw [e];exact v.lo,by rw [e];exact v.hi,?_,v.room⟩
  intro j m h
  have a:=v.lo
  have b:=v.hi
  rw [e,←v.off _ m h]
  unfold bit
  rw [ix _ (by omega) (by omega),ix _ (by omega) (by omega)]

def pointer (copy : Bool) :=
  if copy then (block [.mov 37 35] ;;ₚ many 37 17) ;;ₚ block [.get 37 37]
  else block [.mov 37 24]
def seed (copy : Bool) := (pointer copy ;;ₚ block [.mov 38 21,.lit 39 0]) ;;ₚ trip copy

structure Seeded (x y : Ctrl F P) (w : Books P) (T N n : Nat) : Prop where
  keep : ∀i,i<37 ∨ 40<i → i<T+N ∨ T+2*N≤i → y.index i=x.index i
  data : ∀j,j+n<N/2 → j∉w.cs → pair y (T+N) j=w.link j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem pointerRun (sc : Scalars P) (u : Input F P) (copy : Bool)
    (z : x.index 35=Z) (l : 49≤Z) (t : x.index 24=T) :
    ∃y,Runs sc u (pointer copy) x y 19 ∧ Untouched x y 37 37 ∧
      y.index 37=originAt copy x Z T := by
  cases copy
  · exact ⟨_,(straight sc u x [.mov 37 24]).mono (by decide),
      ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,t⟩
  let m:=setI x 37 (x.index 35)
  let v:=setI m 37 (m.index 37+17)
  have e : Runs sc u (block [.mov 37 35]) x m 1:=straight sc u x _
  have b : Runs sc u (many 37 17) m v 17:=manyRun sc u m 37 17
  refine ⟨_,(e.seq b).seq (straight sc u v [.get 37 37]),⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro i h
    simp only [v,m,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have p : v.index 37=Z+17 := congrArg (·+17) z
  change v.index (v.index 37)=x.index (Z+17)
  rw [p]
  unfold v m
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem seedRun (sc : Scalars P) (u : Input F P)
    (src : Dormant copy x w₀ T N n Z) (z : x.index 35=Z) (l : 49≤Z)
    (t : x.index 24=T) (dim : x.index 1=N) (dst : x.index 21=T+N) :
    ∃y,Runs sc u (seed copy) x y (N*7+22) ∧ Seeded x y w₀ T N n := by
  have lo:=src.lo
  have hi:=src.hi
  obtain ⟨m,p,f,ptr⟩:=pointerRun sc u copy z l t
  let v:=setI (setI m 38 (m.index 21)) 39 0
  have h : Runs sc u (block [.mov 38 21,.lit 39 0]) m v 2:=straight sc u m _
  have ix (i : Nat) (g : i<37 ∨ 40<i) : v.index i=x.index i:=by
    unfold v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),f.same _ (by omega)]
  have a : v.index 38=T+N:=(f.same _ (by decide)).trans dst
  obtain ⟨y,b,d⟩:=tripRun sc u copy lo (by omega : originAt copy x Z T+N≤T+N)
    ((ix 1 (by decide)).trans dim) ptr a rfl
  refine ⟨y,((p.seq h).seq b).mono (by omega),?_,?_,d.val.trans f.val,d.field.trans f.field,
    d.res.trans f.res⟩
  · intro i g a
    exact (d.keep _ g (by omega)).trans (ix _ g)
  intro j r k
  rw [pair,show T+N+2*j+1=T+N+(2*j+1) by omega,d.data _ (by omega),d.data _ (by omega),
    ←src.off _ r k]
  unfold bit
  rw [ix _ (by omega),ix _ (by omega)]

#print axioms seedRun

end Ink

end Yard
end Trim
end PortGauge
