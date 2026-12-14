import PortEpochSelectChoose
import PortArmRoots
/-! Root comparison for renumbered owners. Follow predecessor pointers
only on actual senders. No gate is read at any dormant owner. -/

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

def parent := block [.get 22 20,.mov 21 22,.inc 21,.get 20 21]
def upward := loop (.le 20 19) parent

theorem parentRun (u : Input F P) (low : 25<T)
    (v : a.LiveState sc) (e : AwakeView a d ms ds)
    (dir : Directory T N x d.s) (sm : i<N) (send : a.s.g.role i=.plus)
    (ptr : x.index 20=slot T i) :
    ∃ y, Runs sc u parent x y 4 ∧ Untouched x y 20 22 ∧
      y.index 22=owner T N (d.s.g.block i) ∧
      y.index 20=pointer T (a.s.prev (a.s.g.block i)) := by
  let k:=owner T N (d.s.g.block i)
  let b:=setI x 22 k
  let c:=setI (setI b 21 k) 21 (k+1)
  let y:=setI c 20 (x.index (k+1))
  have eq : x.index (x.index 20)=k:=by rw [ptr,dir.slots.addr _ sm]
  have val : c.index (k+1)=x.index (k+1):=by
    unfold c b;unfold k owner;repeat rw [set_ne _ _ (by omega)]
  have one : Runs sc u parent x y 4:=by
    have p:=straight sc u x [.get 22 20,.mov 21 22,.inc 21,.get 20 21]
    simp only [after,act,eq,set_eq] at p
    rw [show (setI (setI (setI x 22 k) 21 k) 21 (k+1)).index (k+1)=_ from val] at p
    exact p
  refine ⟨y,one,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro l h;unfold y c b;repeat rw [set_ne _ _ (by omega)]
  · unfold y c b;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_ne _ _ (by decide),
      set_eq]
  rw [show y.index 20=x.index (k+1) from set_eq _ _ _]
  unfold k
  rw [dir.links.prev _ (dir.slots.bounded _ sm),e.prev _ (v.live send) send]

theorem risePositive (h : Rise a.s N i xs) : 0<xs.length := by
  cases h with
  | root => exact Nat.zero_lt_one
  | next => rw [List.length_append,List.length_cons,List.length_nil];omega

theorem upRun (u : Input F P) (low : 25<T)
    (v : a.LiveState sc) (e : AwakeView a d ms ds)
    (dir : Directory T N x d.s) (path : Rise a.s N i xs) (send : a.s.g.role i=.plus)
    (ptr : x.index 20=slot T i) (nil : x.index 19=0) :
    ∃ y, Runs sc u upward x y (xs.length*6+1) ∧ Untouched x y 20 22 ∧
      y.index 22=owner T N (d.s.g.block (xs.headD 0)) ∧ a.s.g.role (xs.headD 0)=.plus := by
  induction path generalizing x with
  | root sm eq =>
    obtain ⟨y,t,b,ans,stop⟩:=parentRun u low v e dir sm send ptr
    have go:¬test x (.le 20 19):=by rw [test,ptr,nil,PortArm.slot];omega
    have last:test y (.le 20 19):=by rw [test,stop,eq,pointer];omega
    exact ⟨y,Runs.again go t (Runs.stop sc u last _),b,ans,send⟩
  | @next i j ys sm eq path ih =>
    obtain ⟨y,t,b,ans,next⟩:=parentRun u low v e dir sm send ptr
    have go:¬test x (.le 20 19):=by rw [test,ptr,nil,PortArm.slot];omega
    rw [eq,pointer] at next
    obtain ⟨z,l,f,atRoot,mode⟩:=ih (dir.copy fun _ h _=>b.same _ (by omega))
      (v.book.parent _ _ send eq).1 next ((b.same _ (by decide)).trans nil)
    have first : (ys++[j]).headD 0=ys.headD 0:=by
      cases ys with
      | nil => exact False.elim (Nat.not_lt_zero _ (risePositive path))
      | cons => rfl
    rw [first]
    exact ⟨z,(Runs.again go t l).mono (by rw [List.length_append,List.length_cons,List.length_nil];omega),
      ⟨fun _ h=>(f.same _ h).trans (b.same _ h), f.field.trans b.field,
       f.val.trans b.val,f.res.trans b.res⟩,atRoot,mode⟩

#print axioms upRun
end PortEpoch.Later.Selection
