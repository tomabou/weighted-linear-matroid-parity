import PortChartGaugeFileBoot

/-! Find the logical key of a newly born cut via its physical, possibly permuted list of live slots. The maximum is taken on stored keys, not on stale physical offsets. -/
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

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

def recorded (x : Ctrl F P) (F₀ : Nat) (ks : List Nat) :=
  ∀ i (h : i<ks.length), x.index (x.index (F₀+4*i)+2)=ks[i]

def quiet (i : Nat) := i≠15 ∧ i≠34 ∧ i≠35
structure Pass (x y : Ctrl F P) : Prop where
  ix : ∀i,quiet i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def take := block [.get 34 35,.inc 34,.inc 34,.get 34 34]
def update := fork (.le 15 34) (block [.mov 15 34,.inc 15]) (block [.mov 15 15])
def walk := loop (.le 40 35) ((take ;;ₚ update) ;;ₚ Replay.many 35 4)
def fee (d : Nat) := 13*d+1

theorem recorded.home (h : Home x n R V v₀ f past) :
    recorded x (V+8*physical n) v₀.cs.reverse := by
  intro i m
  have mem:=List.mem_reverse.mp (List.getElem_mem m)
  have b:=(h.address i m).price
  unfold links at b
  rw [b,(h.data _ mem).name]

theorem spareAppend (ks xs : List Nat) :
    Desk.spare (ks++xs)=max (Desk.spare ks) (Desk.spare xs) := by
  induction ks with
  | nil=> simp [Desk.spare]
  | cons k ks ih=>rw [List.cons_append,Desk.spare,Desk.spare,ih];omega

theorem spareReversed (ks : List Nat) : Desk.spare ks.reverse=Desk.spare ks := by
  induction ks with
  | nil=>rfl
  | cons k ks ih=>
    rw [List.reverse_cons,spareAppend,ih,Desk.spare,Desk.spare,Desk.spare];omega


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem updateRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u update x (setI x 15 (max (x.index 15) (x.index 34+1))) 3 := by
  by_cases lt : x.index 15≤x.index 34
  · rw [Nat.max_eq_right (by omega)]
    have e : after sc x [.mov 15 34,.inc 15]=setI x 15 (x.index 34+1) := by
      simp [after,act,setI,put]
      funext i
      by_cases w:i=15 <;> simp [put,w]
    rw [←e]
    exact Runs.yes (d:=.le 15 34) lt (straight sc u x [.mov 15 34,.inc 15]) _
  rw [Nat.max_eq_left (by omega)]
  exact Runs.no (d:=.le 15 34) lt (straight sc u x [.mov 15 15]) _

theorem walkRun (sc : Scalars P) (u : Input F P) (start : x.index 35=F₀)
    (endAt : x.index 40=F₀+4*ks.length) (lo : 49≤F₀)
    (entry : recorded x F₀ ks)
    (range : ∀i,i<ks.length→49≤x.index (F₀+4*i)) :
    ∃ y,Runs sc u walk x y (fee ks.length) ∧ Pass x y ∧
      y.index 15=max (x.index 15) (Desk.spare ks) := by
  induction ks generalizing x F₀ with
  | nil=>
    have e : PortChart.test x (.le 40 35):=by rw [PortChart.test,endAt,start];simp
    exact ⟨x,Runs.stop sc u e _,⟨fun _ _=>rfl,rfl,rfl,rfl⟩,by simp [Desk.spare]⟩
  | cons k ks ih=>
    rw [List.length_cons] at endAt
    have no : ¬PortChart.test x (.le 40 35):=by rw [PortChart.test,endAt,start];omega
    let a:=after sc x [.get 34 35,.inc 34,.inc 34,.get 34 34]
    have r : Runs sc u take x a 4:=straight sc u x _
    have e : a.index 34=k:=by
      have dat:=entry 0 (by simp)
      simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at dat
      have n : 49≤x.index F₀:=by simpa only [Nat.mul_zero,Nat.add_zero] using range 0 (by simp)
      simp [a,after,act,setI,put,start,show x.index F₀+2≠34 by omega,dat]
    let b:=setI a 15 (max (a.index 15) (a.index 34+1))
    let m:=setI b 35 (b.index 35+4)
    have f : Pass x m:=by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro i g
      unfold quiet at g
      simp only [m,b,a,after,act]
      repeat rw [set_ne _ _ (by omega)]
    have now : recorded m (F₀+4) ks:=by
      intro i b
      rw [show F₀+4+4*i=F₀+4*(i+1) by omega]
      have r:=range (i+1) (by simpa)
      rw [f.ix (F₀+_) (by unfold quiet;omega),f.ix _ (by unfold quiet;omega)]
      exact entry (i+1) (by simpa)
    have high : ∀i,i<ks.length→49≤m.index (F₀+4+4*i):=by
      intro i h
      rw [f.ix _ (by unfold quiet;omega),show F₀+4+4*i=F₀+4*(i+1) by omega]
      exact range _ (by simpa)
    obtain ⟨y,z,g,l⟩:=ih (x:=m) (F₀:=F₀+4)
      (by change x.index 35+4=_;rw [start]) (by rw [f.ix _ (by unfold quiet;decide),endAt];omega)
      (by omega) now high
    refine ⟨y,(Runs.again no ((r.seq (updateRun sc u a)).seq
      (Replay.manyRun sc u b 35 4)) z).mono (by unfold fee;rw [List.length_cons];omega),
      ⟨fun i l=>(g.ix _ l).trans (f.ix _ l),g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩,?_⟩
    have h : m.index 15=max (x.index 15) (k+1):=by
      unfold m b;rw [set_ne _ _ (by decide),set_eq,e];rfl
    rw [l,h,Desk.spare];omega

#print axioms walkRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
