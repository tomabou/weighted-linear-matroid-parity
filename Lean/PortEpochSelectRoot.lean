import PortEpochSelectStep

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (slot owner pointer Directory)
open PortArm.Stack (Rise journey)
variable {N : Nat}

def seek (input : Nat) :=
  block [.mov 20 12] ;;ₚ hop 20 input 2 ;;ₚ block [.lit 19 0] ;;ₚ upward

theorem seekRun (u : Input F P) (low : 25<T)
    (v : a.LiveState sc) (e : AwakeView a d ms ds)
    (dir : Directory T N x d.s) (fit : ∀i∈a.shelf.axes,i<N)
    (input : Nat) (reg : 25<input) (atIx : x.index input=i)
    (send : a.s.g.role i=.plus) (ptr : x.index 12=T) :
    ∃ y, Runs sc u (seek input) x y (11*N+5) ∧ Untouched x y 11 22 ∧
      y.index 12=T ∧ y.index 22=owner T N (d.s.g.block (a.trackAt i).1) ∧
      (a.trackAt i).1∈a.shelf.axes := by
  let k:=setI x 20 (x.index 12)
  let b:=jumped k 20 2 (k.index input)
  let c:=setI b 19 0
  have keeps (l : Nat) (ne : l≠11 ∧ l≠19 ∧ l≠20) : c.index l=x.index l:=by
    unfold c b jumped k;repeat rw [set_ne _ _ (by omega)]
  have src : k.index input=i:=(set_ne _ _ (by omega)).trans atIx
  have mid : c.index 20=slot T i:=by
    unfold c b jumped;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq,src]
    unfold k;rw [set_eq,ptr,PortArm.slot,Nat.mul_comm i 2]
  have first : Runs sc u (block [.mov 20 12]) x k 1:=straight sc u x _
  have lift : Runs sc u (block [.lit 19 0]) b c 1:=straight sc u b _
  have run:=hopRun sc u k 20 input 2 (by omega) (by decide) (by omega)
  have step:=journey v fit send
  obtain ⟨y,q,f,res,mode⟩:=upRun u low v e (dir.copy fun _ h _=>keeps _ (by omega))
    step.rise send mid (set_eq _ _ _)
  have size:=step.size
  have sm:=fit _ (v.live send)
  refine ⟨y,(first.seq (run.seq (lift.seq q))).mono (by rw [src];omega),⟨?_,f.field,f.val,f.res⟩,
    (f.same 12 (by decide)).trans ((keeps _ (by decide)).trans ptr),res,v.live mode⟩
  intro l h;exact (f.same _ (by omega)).trans (keeps _ (by omega))

def both := seek 106 ;;ₚ block [.mov 23 22] ;;ₚ seek 107 ;;ₚ
  equal 23 22 (block [.lit 18 1]) (block [.lit 18 0])

theorem bothRun (u : Input F P) (low : 25<T)
    (v : a.LiveState sc) (e : AwakeView a d ms ds)
    (dir : Directory T N x d.s) (fit : ∀i∈a.shelf.axes,i<N)
    (ptr : x.index 12=T) (pair : PortClockShift.pair x=(i,j)) (hit : a.meet=some (i,j)) :
    ∃ y, Runs sc u both x y (22*N+15) ∧ Untouched x y 11 23 ∧
      y.index 18=(if a.ancestorAt i=a.ancestorAt j then 1 else 0) := by
  obtain ⟨_,si,sj⟩:=(v.found hit).1
  obtain ⟨k,r,f,atK,q,hi⟩:=seekRun u low v e dir fit 106 (by decide)
    (show x.index 106=i from congrArg Prod.fst pair) si ptr
  let b:=setI k 23 (k.index 22)
  have run : Runs sc u (block [.mov 23 22]) k b 1:=straight sc u k _
  have fb (i : Nat) (ne : i<11 ∨ 23<i) : b.index i=x.index i:=
    (set_ne _ _ (by omega)).trans (f.same _ (by omega))
  obtain ⟨m,s,g,_,p,hj⟩:=seekRun u low v e (dir.copy fun _ l _=>fb _ (by omega)) fit 107
    (by decide) ((fb _ (by decide)).trans (show x.index 107=j from congrArg Prod.snd pair))
    sj ((set_ne _ _ (by decide)).trans atK)
  have eq:m.index 23=m.index 22 ↔ a.ancestorAt i=a.ancestorAt j:=by
    rw [g.same 23 (by decide),show b.index 23=k.index 22 from set_eq _ _ _,q,p,
      Desk.ancestorAt,Desk.ancestorAt,←e.same hi hj]
    unfold owner;omega
  let bit:=if a.ancestorAt i=a.ancestorAt j then 1 else 0
  let y:=setI m 18 bit
  have last:Runs sc u (equal 23 22 (block [.lit 18 1]) (block [.lit 18 0])) m y 4:=by
    by_cases h:a.ancestorAt i=a.ancestorAt j
    · simp only [y,bit,ite_eq_left h]
      exact (Runs.eq (eq.mpr h) (straight sc u m [.lit 18 1]) _).mono (by decide)
    simp only [y,bit,ite_eq_right h]
    exact Runs.ne (mt eq.mp h) (straight sc u m [.lit 18 0]) _
  refine ⟨y,(r.seq (run.seq (s.seq last))).mono (by omega),⟨?_,g.field.trans f.field,
    g.val.trans f.val,g.res.trans f.res⟩,set_eq _ _ _⟩
  intro i l
  exact (set_ne _ _ (by omega)).trans ((g.same _ (by omega)).trans (fb _ l))

#print axioms bothRun
end PortEpoch.Later.Selection
